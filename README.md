# Grabix Instamart

Fills the Instamart cart in each account, checks address and price, and stops at the payment page. You pay yourself.

Needs Google Chrome and Node.js 20 or newer.

    npm install
    npm start

Opens at http://127.0.0.1:8795 and only answers this PC.

- One Chrome profile per account. Log in once with **Open Chrome**.
- At most 1 to 3 Chrome windows are open at a time. Other accounts wait in a queue.
- Logins and settings are saved in `.grabix-instamart` in your user folder, outside this repo.
- Never commit HAR files. They can hold card numbers and login tokens.
