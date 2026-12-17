(function () {
  var ROOT = document.body.getAttribute('data-root') || '';
  var form = document.getElementById('searchForm');
  var input = document.getElementById('searchInput');
  var status = document.getElementById('searchStatus');
  var results = document.getElementById('searchResults');
  if (!form || !input) return;
  var entries = null;
  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }
  function load() {
    if (entries) return Promise.resolve(entries);
    status.textContent = 'Loading search index…';
    return fetch(ROOT + 'data/search-index.json').then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.json();
    }).then(function (data) {
      entries = data;
      return entries;
    });
  }
  function render(q) {
    q = (q || '').trim();
    if (!entries) return;
    results.innerHTML = '';
    if (!q) {
      status.textContent = 'Type a word, statement name, project, or term.';
      return;
    }
    var lq = q.toLowerCase();
    var words = lq.split(/\s+/).filter(Boolean);
    var hits = [];
    for (var i = 0; i < entries.length; i++) {
      var e = entries[i];
      var hay = (e.t + ' ' + e.k + ' ' + e.x).toLowerCase();
      var ok = true;
      for (var j = 0; j < words.length; j++) {
        if (hay.indexOf(words[j]) === -1) { ok = false; break; }
      }
      if (ok) hits.push(e);
      if (hits.length >= 80) break;
    }
    status.textContent = hits.length ? hits.length + (hits.length >= 80 ? '+ matches (showing 80)' : ' match' + (hits.length === 1 ? '' : 'es')) : 'No matches in the site index. For glossary entries use the Glossary page.';
    var list = document.createElement('div');
    list.className = 'proof-list';
    hits.forEach(function (e) {
      var div = document.createElement('div');
      div.style.cssText = 'padding:9px 0;border-bottom:1px solid var(--line2)';
      var snippet = (e.x || '').slice(0, 300);
      if ((e.x || '').length > 300) snippet += '…';
      div.innerHTML = '<a class="name" href="' + ROOT + e.u + '">' + esc(e.t) + '</a> ' +
        '<span class="pill">' + esc(e.k) + '</span>' +
        '<div class="small muted">' + esc(snippet) + '</div>';
      list.appendChild(div);
    });
    results.appendChild(list);
  }
  function update(q) {
    try {
      var u = new URL(window.location.href);
      if (q) u.searchParams.set('q', q); else u.searchParams.delete('q');
      history.replaceState(null, '', u);
    } catch (e) {}
    render(q);
  }
  form.addEventListener('submit', function (ev) {
    ev.preventDefault();
    update(input.value);
  });
  input.addEventListener('input', function () {
    clearTimeout(input._t);
    input._t = setTimeout(function () { update(input.value); }, 160);
  });
  var q0 = new URLSearchParams(location.search).get('q') || '';
  input.value = q0;
  load().then(function () { render(q0); }).catch(function (e) {
    status.textContent = 'Could not load search index: ' + e.message;
  });
})();
