'use strict';
// Grabix Instamart. Runs on your own PC and drives your own Chrome, one profile per account.
// It fills the cart, checks address and price, and opens the payment page. It never pays.
const http = require('node:http');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawn } = require('node:child_process');
const { randomUUID } = require('node:crypto');
const { chromium } = require('playwright-core');

const PORT = Number(process.env.PORT || 8795);
const SITE = process.env.INSTAMART_URL || 'https://instamart.in';
const HOME = process.env.GRABIX_HOME || path.join(os.homedir(), '.grabix-instamart');
const HEADLESS = process.env.HEADLESS === '1';
const WAIT_MS = Number(process.env.WAIT_MS || 10 * 60_000); // how long a step waits for you
const STEP_MS = Number(process.env.STEP_MS || 25_000);
const MIN_CHECK = Number(process.env.MIN_CHECK || 20); // seconds between stock checks, at least

const PHONE = {
  viewport: { width: 393, height: 852 }, deviceScaleFactor: 2, isMobile: true, hasTouch: true,
  userAgent: 'Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/{v}.0.0.0 Mobile Safari/537.36',
};

const S = {
  product: '[data-testid="item-collection-pdp-details"]',
  priceBox: '[data-testid="item-collection-pdp-price-section"]',
  price: '[data-testid="item-offer-price"]',
  plus: '[data-testid="add_buttons_plus"]',
  minus: '[data-testid="add_buttons_minus"]',
  center: '[data-testid="add_buttons_center"]',
  cartItem: '[data-testid="cart-item-name"]',
  cartCount: '[data-testid="items-length"]',
  overlay: '[aria-label="Close overlay"]',
  addressLine: '[data-testid="address-line"]',
  changeAddress: '[data-testid="address-details-container"]',
  addressRow: '[data-testid="address-item-container"]',
  proceed: '[aria-label="Make payment, tap to go to payment"]',
};

fs.mkdirSync(HOME, { recursive: true });
const STATE_FILE = path.join(HOME, 'state.json');
const fresh = { accounts: [], products: [], settings: { maxTotal: 0, together: 2, waitForStock: false, checkEvery: 30 } };
let state = structuredClone(fresh);
if (fs.existsSync(STATE_FILE)) {
  const saved = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
  state = { ...fresh, ...saved, settings: { ...fresh.settings, ...saved.settings } };
}
const save = () => {
  fs.writeFileSync(STATE_FILE + '.tmp', JSON.stringify(state, null, 2));
  fs.renameSync(STATE_FILE + '.tmp', STATE_FILE);
};

const windows = new Map(); // account id -> browser context
const opening = new Map();
const light = new Set();   // accounts running without product photos
const jobs = new Map();    // account id -> { phase, text, total }
const log = [];
let run = null;            // { stopped }

function note(kind, text) {
  log.unshift({ at: Date.now(), kind, text });
  log.length = Math.min(log.length, 200);
}
function setJob(account, phase, text, total) {
  const before = jobs.get(account.id);
  jobs.set(account.id, { phase, text, total: total ?? before?.total ?? null });
  if (before?.text !== text) note({ error: 'err', you: 'warn', payment: 'ok' }[phase] || 'info', `${account.name}: ${text}`);
}

class Stop extends Error {}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const checkStopped = (r) => { if (r.stopped) throw new Stop('Stopped'); };
async function pause(ms, r) {
  const end = Date.now() + ms;
  while (Date.now() < end) { checkStopped(r); await sleep(Math.min(300, end - Date.now() + 1)); }
}
const rupees = (text) => {
  const m = String(text || '').replace(/,/g, '').match(/\d+(?:\.\d+)?/);
  return m ? Number(m[0]) : null;
};
const plain = (text) => String(text || '').toLowerCase().replace(/[^\p{L}\p{N}]+/gu, ' ').trim();
const addressFits = (wanted, line) => {
  const have = ` ${plain(line)} `;
  const words = plain(wanted).split(' ').filter(Boolean);
  return words.length > 0 && words.every((w) => have.includes(` ${w} `));
};

// ---- Chrome windows ----

async function openWindow(account) {
  if (windows.has(account.id)) return windows.get(account.id);
  if (!opening.has(account.id)) opening.set(account.id, (async () => {
    const dir = path.join(HOME, 'profiles', account.id);
    fs.mkdirSync(dir, { recursive: true });
    const options = { headless: HEADLESS, args: ['--window-size=430,980'], viewport: PHONE.viewport,
      deviceScaleFactor: PHONE.deviceScaleFactor, isMobile: PHONE.isMobile, hasTouch: PHONE.hasTouch,
      userAgent: PHONE.userAgent.replace('{v}', state.chromeVersion || '140') };
    if (process.env.CHROME_PATH) options.executablePath = process.env.CHROME_PATH;
    else options.channel = 'chrome';
    let context = await chromium.launchPersistentContext(dir, options);
    const real = context.browser()?.version()?.split('.')[0];
    if (real && real !== state.chromeVersion) {
      // Phone view must name the Chrome version that is really installed.
      state.chromeVersion = real; save();
      await context.close();
      options.userAgent = PHONE.userAgent.replace('{v}', real);
      context = await chromium.launchPersistentContext(dir, options);
    }
    // Product photos are most of the load, so they are skipped until a person needs to look.
    await context.route((u) => /^media-assets\.swiggy\.com$/.test(u.hostname), (route) => (light.has(account.id) ? route.abort() : route.continue()));
    context.on('page', watch(account));
    context.pages().forEach(watch(account));
    context.on('close', () => { if (windows.get(account.id) === context) windows.delete(account.id); });
    windows.set(account.id, context);
    return context;
  })().finally(() => opening.delete(account.id)));
  return opening.get(account.id);
}
async function pageOf(account) {
  const context = await openWindow(account);
  return context.pages()[0] || context.newPage();
}


// What Instamart itself last said about each account's cart.
const carts = new Map();
const blocked = new Map(); // account id -> true while Instamart shows its own "are you human" check

function readCart(json) {
  const cart = json?.data?.data;
  if (!cart || !Array.isArray(cart.items)) return null;
  return {
    total: typeof cart.bill?.toPay === 'number' ? cart.bill.toPay : null,
    message: json.data.statusMessage || '',
    items: cart.items.map((it) => ({
      spin: it.metadata?.variations?.[0]?.spin || '', name: it.name || 'Item',
      quantity: Number(it.quantity) || 0, out: !!it.outOfStock,
    })),
  };
}
const watch = (account) => (page) => page.on('response', async (res) => {
  try {
    const url = new URL(res.url());
    if (url.origin !== new URL(SITE).origin) return;
    if (res.request().isNavigationRequest() && res.frame() === page.mainFrame()) {
      const s = res.status();
      if (s === 403 || s === 405 || s === 429) blocked.set(account.id, true);
      else if (s < 300) blocked.delete(account.id);
    }
    if (url.pathname.endsWith('/checkout/v2/cart') && res.ok()) {
      const cart = readCart(await res.json());
      if (cart) carts.set(account.id, { ...cart, at: Date.now() });
    } else if (url.pathname.endsWith('/auth/verify-otp') && res.ok()) {
      if ((await res.json())?.data?.statusCode === 0) { account.loggedIn = true; save(); note('ok', `${account.name}: logged in`); }
    } else if (url.pathname.endsWith('/auth/logout') && res.ok()) { account.loggedIn = false; save(); }
  } catch { /* the page moved on before the reply was read */ }
});

// ---- one account, from product to payment page ----

// Shows the window, says what is needed, and carries on by itself once `done` is true.
async function askYou(ctx, text, done) {
  light.delete(ctx.account.id);
  setJob(ctx.account, 'you', text);
  await ctx.page.bringToFront().catch(() => {});
  const end = Date.now() + WAIT_MS;
  while (Date.now() < end) {
    checkStopped(ctx.run);
    if (ctx.page.isClosed()) throw new Error('The Chrome window was closed');
    if (await done().catch(() => false)) return;
    await sleep(1000);
  }
  throw new Error(`Waited ${Math.round(WAIT_MS / 60000)} minutes. ${text}`);
}
async function until(ctx, ms, test) {
  const end = Date.now() + ms;
  do {
    checkStopped(ctx.run);
    const value = await test().catch(() => null);
    if (value) return value;
    await sleep(250);
  } while (Date.now() < end);
  return null;
}
const seen = (page, selector) => page.locator(selector).first().isVisible();

async function go(ctx, url, ready) {
  await ctx.page.goto(url, { waitUntil: 'domcontentloaded', timeout: 45_000 });
  if (await until(ctx, STEP_MS, () => ready())) return;
  if (blocked.get(ctx.account.id)) {
    await askYou(ctx, 'Instamart is showing its own check. Finish it in the Chrome window.', ready);
    return;
  }
  if (/\/auth\b/.test(ctx.page.url())) {
    await askYou(ctx, 'Log in to Instamart in the Chrome window, then open the page again.', ready);
    return;
  }
  throw new Error('The Instamart page did not open properly. Press Show Chrome to look.');
}

async function quantityOnPage(page) {
  // null = no Add button, so it can't be bought right now
  return page.locator(S.priceBox).first().evaluate((box) => {
    const shown = (e) => e && e.getClientRects().length > 0;
    const centers = [...box.querySelectorAll('[data-testid="add_buttons_center"]')].filter(shown);
    if (!centers.length) return null;
    if (centers.some((e) => /^add$/i.test((e.getAttribute('aria-label') || e.innerText).trim()))) return 0;
    const n = centers.map((e) => parseInt(e.innerText, 10)).find(Number.isFinite);
    return n ?? null;
  });
}

async function addProduct(ctx, product) {
  const { page, account } = ctx;
  const open = () => go(ctx, product.url, () => seen(page, S.priceBox));
  setJob(account, 'running', `Opening ${product.name}`);
  await open();
  for (;;) {
    checkStopped(ctx.run);
    let have = await until(ctx, 4000, async () => { const n = await quantityOnPage(page); return n === null ? null : { n }; });
    if (have) { ctx.have = have.n; break; }
    if (!state.settings.waitForStock) throw new Error(`${product.name} is not in stock for this address`);
    setJob(account, 'waiting', `${product.name} is out of stock. Checking every ${state.settings.checkEvery} seconds.`);
    await pause(state.settings.checkEvery * 1000, ctx.run);
    await open();
  }
  if (product.maxPrice) {
    const price = rupees(await page.locator(`${S.product} ${S.price}`).first().innerText());
    if (price === null) throw new Error(`Could not read the price of ${product.name}`);
    if (price > product.maxPrice) throw new Error(`${product.name} is ₹${price}, above your limit of ₹${product.maxPrice}`);
  }
  const box = page.locator(S.priceBox).first();
  while (ctx.have !== product.quantity) {
    checkStopped(ctx.run);
    const target = ctx.have + (ctx.have < product.quantity ? 1 : -1);
    const button = ctx.have === 0 ? S.center : target > ctx.have ? S.plus : S.minus;
    await box.locator(button).first().click({ timeout: 8000 });
    const ok = await until(ctx, 6000, async () => (await quantityOnPage(page)) === target);
    if (!ok) throw new Error(`Instamart allowed only ${(await quantityOnPage(page)) ?? 0} of ${product.name}`);
    ctx.have = target;
  }
  await sleep(800); // let the site save the cart
}

const spinOf = (url) => new URL(url).pathname.split('-').pop().toUpperCase();
function cartProblem(accountId, products, since) {
  const cart = carts.get(accountId);
  if (!cart || cart.at < since) return 'Could not read the cart';
  const want = new Map(products.map((p) => [spinOf(p.url), p]));
  const gone = cart.items.find((i) => i.out);
  if (gone) return `${gone.name} just went out of stock`;
  const extra = cart.items.filter((i) => !want.has(i.spin));
  if (extra.length) return `Remove other items from the cart: ${extra.map((i) => i.name).slice(0, 3).join(', ')}`;
  for (const [spin, p] of want) {
    const n = cart.items.filter((i) => i.spin === spin).reduce((a, i) => a + i.quantity, 0);
    if (n !== p.quantity) return `${p.name}: the cart has ${n}, you asked for ${p.quantity}`;
  }
  return '';
}

async function chooseAddress(ctx) {
  const { page, account } = ctx;
  const fits = async () => await seen(page, S.addressLine) && addressFits(account.address, await page.locator(S.addressLine).first().innerText());
  if (await fits()) return;
  setJob(account, 'running', 'Choosing the address');
  const button = page.locator(S.changeAddress).or(page.getByText('Select Address', { exact: true })).first();
  if (await button.isVisible().catch(() => false)) {
    await button.click({ timeout: 8000 }).catch(() => {});
    await until(ctx, 6000, () => seen(page, S.addressRow));
    const rows = page.locator(S.addressRow);
    const right = [];
    for (let i = 0; i < await rows.count(); i++) if (addressFits(account.address, await rows.nth(i).innerText())) right.push(i);
    if (right.length === 1) {
      await rows.nth(right[0]).click({ timeout: 8000 });
      if (await until(ctx, 8000, fits)) return;
    }
  }
  await askYou(ctx, `Choose or add the address with "${account.address}" in the Chrome window, then open the cart. It carries on by itself.`, fits);
}

async function buy(account, r) {
  const products = r.products;
  light.add(account.id);
  const ctx = { account, run: r, page: await pageOf(account), have: 0 };
  const { page } = ctx;
  for (const p of products) await addProduct(ctx, p);

  setJob(account, 'running', 'Checking the cart');
  const since = Date.now();
  const cartReady = async () => /\/cart/.test(page.url()) && (await seen(page, S.cartItem));
  await go(ctx, `${SITE}/cart`, cartReady);
  if (await seen(page, S.overlay).catch(() => false)) await page.locator(S.overlay).first().click({ timeout: 3000 }).catch(() => {});
  await chooseAddress(ctx);

  await until(ctx, 6000, async () => cartProblem(account.id, products, since) !== 'Could not read the cart');
  const problem = cartProblem(account.id, products, since);
  if (/^Remove other items/.test(problem)) await askYou(ctx, problem, async () => !cartProblem(account.id, products, since));
  else if (problem) throw new Error(problem);

  const limit = state.settings.maxTotal;
  const total = carts.get(account.id).total;
  if (limit && (total === null || total > limit)) throw new Error(total === null ? 'Could not read the total' : `The total is ₹${total}, above your limit of ₹${limit}`);
  light.delete(account.id);
  setJob(account, 'running', 'Opening the payment page', total);
  await page.locator(S.proceed).or(page.getByText('Proceed to Pay', { exact: true })).first().click({ timeout: 10_000 });
  const pay = await until(ctx, STEP_MS, async () => {
    if (!/\/payment\b/.test(page.url())) return null;
    const m = (await page.locator('body').innerText()).match(/Total:\s*₹\s*([\d,.]+)/);
    return m ? { total: rupees(m[1]) } : null;
  });
  if (!pay) throw new Error('The payment page did not open. Press Show Chrome to look.');
  if (limit && pay.total > limit) {
    await page.goto(`${SITE}/cart`).catch(() => {});
    throw new Error(`The total changed to ₹${pay.total}, above your limit of ₹${limit}`);
  }
  await page.bringToFront().catch(() => {});
  setJob(account, 'payment', `Ready. Pay ₹${pay.total} in this account's Chrome window.`, pay.total);
  // Keep this place in the queue until you are done, so only a few windows are ever open.
  while (!page.isClosed() && !r.stopped) await sleep(500);
  if (page.isClosed()) setJob(account, 'done', 'Window closed. Check My Orders to be sure it was placed.');
}

async function start() {
  const accounts = state.accounts.filter((a) => a.on);
  const r = { stopped: false, products: structuredClone(state.products.filter((p) => p.on)) };
  if (run) throw new Error('Already running');
  if (!accounts.length) throw new Error('Tick at least one account');
  if (!r.products.length) throw new Error('Tick at least one product');
  const noAddress = accounts.find((a) => !plain(a.address));
  if (noAddress) throw new Error(`Add the address words for ${noAddress.name}`);
  run = r;
  jobs.clear();
  accounts.forEach((a) => jobs.set(a.id, { phase: 'queued', text: 'Waiting for its turn', total: null }));
  note('info', `Started ${accounts.length} account${accounts.length > 1 ? 's' : ''}`);
  const queue = [...accounts];
  const worker = async () => {
    for (let a = queue.shift(); a; a = queue.shift()) {
      if (r.stopped) { setJob(a, 'stopped', 'Stopped'); continue; }
      try { await buy(a, r); } catch (e) {
        light.delete(a.id);
        if (e instanceof Stop || r.stopped) setJob(a, 'stopped', 'Stopped');
        else setJob(a, 'error', /closed/i.test(e.message) ? 'The Chrome window was closed' : e.message.split('\n')[0].slice(0, 200));
        await windows.get(a.id)?.close().catch(() => {});
      }
    }
  };
  Promise.all(Array.from({ length: Math.min(state.settings.together, accounts.length) }, worker)).finally(() => { if (run === r) run = null; });
}

// ---- local page ----

const text = (v, max) => String(v ?? '').trim().slice(0, max);
const whole = (v, min, max, name) => {
  const n = Number(v);
  if (!Number.isInteger(n) || n < min || n > max) throw new Error(`${name} must be ${min} to ${max}`);
  return n;
};
const find = (list, id) => { const x = list.find((i) => i.id === id); if (!x) throw new Error('Not found'); return x; };
const idle = () => { if (run) throw new Error('Stop the run first'); };

function productFrom(b) {
  let url;
  try { url = new URL(text(b.url, 500)); } catch { throw new Error('Paste the full product link from instamart.in'); }
  if (url.origin !== new URL(SITE).origin || !/^\/p\/[\w%-]+-[A-Z0-9]{8,14}\/?$/i.test(url.pathname)) throw new Error('Paste a product link like https://instamart.in/p/name-ABC123XYZ9');
  const clean = url.origin + url.pathname.replace(/\/$/, '');
  const slug = url.pathname.replace(/^\/p\//, '').replace(/-[A-Z0-9]+\/?$/i, '').replace(/-/g, ' ');
  return { url: clean, name: text(b.name, 60) || slug.replace(/^./, (c) => c.toUpperCase()).slice(0, 60),
    quantity: whole(b.quantity, 1, 50, 'Quantity'), maxPrice: whole(b.maxPrice || 0, 0, 1_000_000, 'Price limit') };
}

const actions = {
  'account:add'(b) {
    const name = text(b.name, 30); const address = text(b.address, 80);
    if (!name || !plain(address)) throw new Error('Fill in the name and the address words');
    state.accounts.push({ id: randomUUID(), name, address, on: true, loggedIn: false });
  },
  'account:edit'(b) {
    idle();
    const a = find(state.accounts, b.id);
    if ('on' in b) a.on = !!b.on;
    if ('address' in b) { if (!plain(b.address)) throw new Error('The address words can\'t be empty'); a.address = text(b.address, 80); }
  },
  async 'account:open'(b) {
    const a = find(state.accounts, b.id);
    const page = await pageOf(a);
    if (!run && !page.url().startsWith(SITE)) await page.goto(SITE, { waitUntil: 'domcontentloaded' });
    await page.bringToFront();
  },
  async 'account:close'(b) { await windows.get(find(state.accounts, b.id).id)?.close(); },
  async 'account:remove'(b) {
    idle();
    const a = find(state.accounts, b.id);
    await windows.get(a.id)?.close();
    fs.rmSync(path.join(HOME, 'profiles', a.id), { recursive: true, force: true, maxRetries: 5, retryDelay: 300 });
    state.accounts = state.accounts.filter((x) => x !== a);
    jobs.delete(a.id);
  },
  'product:add'(b) {
    idle();
    const p = productFrom(b);
    if (state.products.some((x) => spinOf(x.url) === spinOf(p.url))) throw new Error('This product is already in the list');
    state.products.push({ id: randomUUID(), on: true, ...p });
  },
  'product:edit'(b) { idle(); find(state.products, b.id).on = !!b.on; },
  'product:remove'(b) { idle(); state.products = state.products.filter((x) => x.id !== b.id); },
  settings(b) {
    idle();
    state.settings = { maxTotal: whole(b.maxTotal || 0, 0, 1_000_000, 'Total limit'), together: whole(b.together, 1, 3, 'Accounts at the same time'),
      waitForStock: !!b.waitForStock, checkEvery: whole(b.checkEvery, MIN_CHECK, 3600, 'Seconds between checks') };
  },
  async start() { await start(); },
  stop() { if (run) { run.stopped = true; note('warn', 'Stopping'); } },
};

const HOSTS = new Set([`127.0.0.1:${PORT}`, `localhost:${PORT}`]);
const server = http.createServer(async (req, res) => {
  const send = (code, body, type = 'application/json') => {
    res.writeHead(code, { 'content-type': `${type}; charset=utf-8`, 'cache-control': 'no-store', 'x-frame-options': 'DENY', 'x-content-type-options': 'nosniff' });
    res.end(type === 'application/json' ? JSON.stringify(body) : body);
  };
  try {
    // Only this PC's own page may talk to the app, not another website open in the browser.
    if (!HOSTS.has(req.headers.host)) return send(403, { error: 'Not allowed' });
    if (req.method === 'GET' && req.url === '/') return send(200, fs.readFileSync(path.join(__dirname, 'index.html')), 'text/html');
    if (req.method === 'GET' && req.url === '/api/state') {
      return send(200, { ...state, running: !!run, minCheck: MIN_CHECK, jobs: Object.fromEntries(jobs), open: [...windows.keys()], log: log.slice(0, 60) });
    }
    if (req.method === 'POST' && req.url === '/api/do') {
      if (req.headers.origin !== `http://${req.headers.host}` || !/^application\/json/.test(req.headers['content-type'] || '')) return send(403, { error: 'Not allowed' });
      let raw = '';
      for await (const c of req) { raw += c; if (raw.length > 20_000) return send(413, { error: 'Too long' }); }
      const { action, ...body } = JSON.parse(raw);
      if (!Object.hasOwn(actions, action)) return send(404, { error: 'Unknown action' });
      await actions[action](body);
      save();
      return send(200, { ok: true });
    }
    send(404, { error: 'Not found' });
  } catch (e) {
    const m = String(e.message).split('\n')[0];
    send(400, { error: /Chromium distribution 'chrome' is not found|Executable doesn't exist/.test(e.message) ? 'Google Chrome is not installed on this PC' : m.slice(0, 200) });
  }
});
server.on('error', (e) => { console.error(e.code === 'EADDRINUSE' ? `Port ${PORT} is busy. Grabix Instamart may already be open.` : e.message); process.exit(1); });
server.listen(PORT, '127.0.0.1', () => {
  const url = `http://127.0.0.1:${PORT}`;
  console.log(`Grabix Instamart is ready: ${url}`);
  if (process.platform === 'win32' && !HEADLESS) spawn('cmd', ['/c', 'start', '', url], { detached: true, stdio: 'ignore' }).unref();
});
process.on('SIGINT', async () => { if (run) run.stopped = true; await Promise.allSettled([...windows.values()].map((c) => c.close())); process.exit(0); });
