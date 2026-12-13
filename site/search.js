"use strict";

const field = document.querySelector("#query");
const standalone = document.querySelector("#independent");
const rows = [...document.querySelectorAll("details")].map(el => ({
  el, text: el.textContent.toLowerCase()
}));
document.querySelector(".controls").hidden = false;

function filter() {
  const words = field.value.toLowerCase().trim().split(/\s+/);
  let visible = 0;
  for (const {el, text} of rows) {
    el.hidden = (standalone.checked && !el.hasAttribute("data-standalone")) ||
      !words.every(word => text.includes(word));
    if (!el.hidden) visible += 1;
  }
  document.querySelector("#count").textContent = visible === 1 ? "1 statement" : visible + " statements";
  document.querySelector("#empty").hidden = visible !== 0;
}
function openStatement() {
  const entry = document.getElementById(location.hash.slice(1));
  if (!entry || entry.tagName !== "DETAILS") return;
  if (entry.hidden) {
    field.value = "";
    standalone.checked = false;
    filter();
  }
  entry.open = true;
  entry.scrollIntoView({block: "start"});
}
field.addEventListener("input", filter);
standalone.addEventListener("change", filter);
window.addEventListener("hashchange", openStatement);
document.querySelector(".start").addEventListener("click", event => {
  if (event.target.hash === location.hash) openStatement();
});
filter();
openStatement();
