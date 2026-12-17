(function () {
  var ROOT = document.body.getAttribute('data-root') || '';
  var qEl = document.getElementById('gq');
  var kindEl = document.getElementById('gkind');
  var projEl = document.getElementById('gproj');
  var statusEl = document.getElementById('gstatus');
  var resultsEl = document.getElementById('gresults');
  var detailEl = document.getElementById('gdetail');
  if (!qEl) return;
  var uids = [], names = [], lower = [], kinds = [], projects = [];
  var shardCache = new Map();
  var loaded = false;
  var MAX = 100;
  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }
  function gzText(url) {
    if (!('DecompressionStream' in window)) return Promise.reject(new Error('Gzip decompression is unavailable.'));
    return fetch(url).then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + url);
      return r.arrayBuffer();
    }).then(function (buf) {
      var ds = new DecompressionStream('gzip');
      var stream = new Blob([buf]).stream().pipeThrough(ds);
      return new Response(stream).text();
    });
  }
  function addOption(sel, value, label) {
    var o = document.createElement('option');
    o.value = value; o.textContent = label; sel.appendChild(o);
  }
  function load() {
    statusEl.textContent = 'Loading glossary name index (about 4.5 MB gz, 358,842 entries)…';
    return gzText(ROOT + 'data/glossary_names.jsonl.gz').then(function (text) {
      var lines = text.split('\n');
      var kc = new Map(), pc = new Map();
      for (var i = 0; i < lines.length; i++) {
        var l = lines[i]; if (!l) continue;
        var o = JSON.parse(l);
        uids.push(o.u); names.push(o.n); lower.push(o.n.toLowerCase());
        kinds.push(o.k); projects.push(o.p);
        kc.set(o.k, (kc.get(o.k) || 0) + 1);
        pc.set(o.p, (pc.get(o.p) || 0) + 1);
      }
      Array.from(kc.keys()).sort().forEach(function (k) { addOption(kindEl, k, k + ' (' + kc.get(k) + ')'); });
      Array.from(pc.keys()).sort().forEach(function (p) { addOption(projEl, p, p + ' (' + pc.get(p) + ')'); });
      loaded = true;
      statusEl.textContent = 'Loaded ' + names.length.toLocaleString() + ' glossary entries. Type a name substring.';
      var q0 = new URLSearchParams(location.search).get('q');
      if (q0) { qEl.value = q0; doSearch(); }
    }).catch(function (e) {
      statusEl.textContent = 'Could not load glossary: ' + e.message;
    });
  }
  function loadShard(idx) {
    if (shardCache.has(idx)) return shardCache.get(idx);
    var name = 'g-' + String(idx).padStart(2, '0');
    var p = gzText(ROOT + 'data/glossary_shards/' + name + '.jsonl.gz').then(function (text) {
      var m = new Map();
      var lines = text.split('\n');
      for (var i = 0; i < lines.length; i++) {
        if (!lines[i]) continue;
        var o = JSON.parse(lines[i]);
        m.set(o.u, o);
      }
      return m;
    });
    shardCache.set(idx, p);
    return p;
  }
  function showDetail(uid) {
    detailEl.innerHTML = '<div class="muted">Loading entry…</div>';
    loadShard(uid % 32).then(function (m) {
      var e = m.get(uid);
      if (!e) { detailEl.innerHTML = '<div class="notice">Entry not found in shard.</div>'; return; }
      var h = '<h3>' + esc(e.n) + '</h3>';
      h += '<div><span class="pill">' + esc(e.k) + '</span>';
      h += '<a class="pill" href="' + ROOT + 'dossiers/' + encodeURIComponent(e.p) + '.html">' + esc(e.p) + '</a>';
      h += '<span class="pill">uid ' + e.u + '</span></div>';
      h += '<p class="small muted">Statement</p><div class="stmt">' + esc(e.s || '—') + '</div>';
      if (e.m) h += '<p class="small muted mt">Gloss / meaning</p><div class="mean small">' + esc(e.m) + '</div>';
      h += '<p class="small mt">';
      h += '<a href="' + ROOT + 'docs/search.html?q=' + encodeURIComponent(e.n) + '&project=' + encodeURIComponent(e.p) + '">Open in docs search</a> · ';
      h += '<a href="' + ROOT + 'glossary.html?q=' + encodeURIComponent(e.n) + '">Permalink</a></p>';
      detailEl.innerHTML = h;
    }).catch(function (err) {
      detailEl.innerHTML = '<div class="notice">Could not load shard: ' + esc(err.message) + '</div>';
    });
  }
  function doSearch() {
    if (!loaded) return;
    var q = (qEl.value || '').trim().toLowerCase();
    var kf = kindEl.value, pf = projEl.value;
    var total = 0, out = [];
    for (var i = 0; i < names.length; i++) {
      if (kf && kinds[i] !== kf) continue;
      if (pf && projects[i] !== pf) continue;
      if (q && lower[i].indexOf(q) === -1) continue;
      total++;
      if (out.length < MAX) out.push(i);
    }
    statusEl.textContent = (total ? total.toLocaleString() + ' match' + (total === 1 ? '' : 'es') : 'No matches') +
      (total > MAX ? ' (showing first ' + MAX + ')' : '') + (q ? '' : ' — showing entries in filter');
    var html = '';
    out.forEach(function (i) {
      html += '<button class="result-item" data-uid="' + uids[i] + '"><span class="rn">' + esc(names[i]) + '</span>' +
        '<div class="meta">' + esc(kinds[i]) + ' · ' + esc(projects[i]) + '</div></button>';
    });
    resultsEl.innerHTML = html;
    resultsEl.scrollTop = 0;
  }
  resultsEl.addEventListener('click', function (ev) {
    var b = ev.target.closest('.result-item');
    if (!b) return;
    Array.prototype.forEach.call(resultsEl.querySelectorAll('.result-item'), function (x) { x.style.background = ''; });
    b.style.background = 'var(--panel2)';
    showDetail(parseInt(b.getAttribute('data-uid'), 10));
  });
  qEl.addEventListener('input', function () { clearTimeout(qEl._t); qEl._t = setTimeout(doSearch, 180); });
  kindEl.addEventListener('change', doSearch);
  projEl.addEventListener('change', doSearch);
  load();
})();
