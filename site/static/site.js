// Theme switch, code copy buttons, the current section in "On this page" and
// client-side search over search-index.js.
(function () {
  "use strict";
  var root = document.documentElement;

  // colour scheme: auto -> dark -> light
  var themeBtn = document.getElementById("theme");
  themeBtn.addEventListener("click", function () {
    var cur = root.dataset.theme || (matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light");
    var next = cur === "dark" ? "light" : "dark";
    root.dataset.theme = next;
    try { localStorage.setItem("tygin-theme", next); } catch (e) {}
  });

  // copy buttons
  document.querySelectorAll(".code").forEach(function (box) {
    var b = document.createElement("button");
    b.type = "button"; b.className = "copy"; b.textContent = "copy";
    b.addEventListener("click", function () {
      var text = box.querySelector("code").innerText;
      (navigator.clipboard ? navigator.clipboard.writeText(text) : Promise.reject()).then(function () {
        b.textContent = "copied";
      }, function () { b.textContent = "failed"; });
      setTimeout(function () { b.textContent = "copy"; }, 1500);
    });
    box.appendChild(b);
  });

  // "On this page": mark the section being read, that is the last listed
  // heading at or above the top of the view.
  (function () {
    var toc = document.querySelector(".toc");
    if (!toc) return;
    var items = [];
    toc.querySelectorAll("a[href^='#']").forEach(function (a) {
      var h = document.getElementById(decodeURIComponent(a.getAttribute("href").slice(1)));
      if (h) items.push({ a: a, h: h });
    });
    var cur = null, queued = false;
    function update() {
      queued = false;
      // where a followed link leaves its heading, with a little slack
      var line = (parseFloat(getComputedStyle(root).scrollPaddingTop) || 0) + 8;
      var next = null;
      for (var i = 0; i < items.length; i++) {
        if (items[i].h.getBoundingClientRect().top > line) break;
        next = items[i];
      }
      // At the end of the page the last sections cannot reach the top:
      // take the one linked to if it is in view, else the last one.
      if (items.length && scrollY > 0 && innerHeight + scrollY >= root.scrollHeight - 2) {
        next = items[items.length - 1];
        items.forEach(function (it) {
          if (location.hash === it.a.getAttribute("href") && it.h.getBoundingClientRect().top >= 0) next = it;
        });
      }
      if (next === cur) return;
      if (cur) { cur.a.classList.remove("cur"); cur.a.removeAttribute("aria-current"); }
      cur = next;
      if (!cur) return;
      cur.a.classList.add("cur");
      cur.a.setAttribute("aria-current", "location");
      // keep the mark visible in a long list, without scrolling the page
      var box = toc.getBoundingClientRect(), r = cur.a.getBoundingClientRect();
      if (r.top < box.top) toc.scrollTop -= box.top - r.top;
      else if (r.bottom > box.bottom) toc.scrollTop += r.bottom - box.bottom;
    }
    function queue() {
      if (!queued) { queued = true; requestAnimationFrame(update); }
    }
    addEventListener("scroll", queue, { passive: true });
    addEventListener("resize", queue);
    addEventListener("hashchange", queue);
    addEventListener("load", queue);
    update();
  })();

  // search
  var q = document.getElementById("q"), out = document.getElementById("results");
  var base = (document.querySelector('link[rel=stylesheet]').getAttribute("href")).replace(/style\.css$/, "");
  var sel = -1, hits = [];

  function esc(s) { return s.replace(/[&<>"]/g, function (c) { return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]; }); }
  function mark(s, words) {
    s = esc(s);
    words.forEach(function (w) { s = s.replace(new RegExp("(" + w.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + ")", "ig"), "<mark>$1</mark>"); });
    return s;
  }
  function search(text) {
    var words = text.toLowerCase().split(/\s+/).filter(Boolean);
    if (!words.length || !window.TYGIN_INDEX) return [];
    var res = [];
    window.TYGIN_INDEX.forEach(function (e) {
      var title = e.Title.toLowerCase(), body = e.Text.toLowerCase(), page = e.Page.toLowerCase(), score = 0;
      for (var i = 0; i < words.length; i++) {
        var w = words[i], s = 0;
        if (title.indexOf(w) >= 0) s += 10 + (title === w ? 10 : 0);
        if (page.indexOf(w) >= 0) s += 3;
        if (body.indexOf(w) >= 0) s += 1;
        if (!s) return;
        score += s;
      }
      res.push({ e: e, score: score });
    });
    res.sort(function (a, b) { return b.score - a.score; });
    return res.slice(0, 12).map(function (r) { return r.e; });
  }
  function snippet(e, words) {
    var t = e.Text, i = -1;
    for (var k = 0; k < words.length && i < 0; k++) i = t.toLowerCase().indexOf(words[k]);
    if (i < 0) return t.slice(0, 90);
    var from = Math.max(0, i - 30);
    return (from ? "…" : "") + t.slice(from, from + 100);
  }
  function show() {
    var text = q.value.trim(), words = text.toLowerCase().split(/\s+/).filter(Boolean);
    hits = search(text); sel = -1;
    if (!text) { out.hidden = true; return; }
    out.innerHTML = hits.length ? hits.map(function (e, i) {
      return '<li><a href="' + base + e.URL + '">' + mark(e.Title, words) + "<small>" + esc(e.Page) + " — " + mark(snippet(e, words), words) + "</small></a></li>";
    }).join("") : '<li class="none">Nothing found.</li>';
    out.hidden = false;
  }
  function move(d) {
    var items = out.querySelectorAll("li");
    if (!hits.length) return;
    if (sel >= 0) items[sel].classList.remove("sel");
    sel = (sel + d + hits.length) % hits.length;
    items[sel].classList.add("sel");
    items[sel].scrollIntoView({ block: "nearest" });
  }
  q.addEventListener("input", show);
  q.addEventListener("focus", show);
  q.addEventListener("keydown", function (ev) {
    if (ev.key === "ArrowDown") { ev.preventDefault(); move(1); }
    else if (ev.key === "ArrowUp") { ev.preventDefault(); move(-1); }
    else if (ev.key === "Enter") { var h = hits[Math.max(sel, 0)]; if (h) location.href = base + h.URL; }
    else if (ev.key === "Escape") { out.hidden = true; q.blur(); }
  });
  document.addEventListener("click", function (ev) { if (!ev.target.closest(".search")) out.hidden = true; });
  document.addEventListener("keydown", function (ev) {
    if (ev.key === "/" && !/input|textarea/i.test(document.activeElement.tagName)) { ev.preventDefault(); q.focus(); }
  });
})();
