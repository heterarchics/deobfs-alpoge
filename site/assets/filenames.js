(function () {
  var ROOT = document.body.getAttribute('data-root') || '';
  var qEl = document.getElementById('fq');
  var projEl = document.getElementById('fproj');
  var statusEl = document.getElementById('fstatus');
  var resultsEl = document.getElementById('fresults');
  if (!qEl) return;
  var rows = null;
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
      return new Response(new Blob([buf]).stream().pipeThrough(ds)).text();
    });
  }
  function render() {
    if (!rows) return;
    var q = (qEl.value || '').trim().toLowerCase();
    var pf = projEl.value;
    var hits = [];
    var total = 0;
    for (var i = 0; i < rows.length; i++) {
      var r = rows[i];
      if (pf && r.project !== pf) continue;
      if (q) {
        var hay = (r.old + ' ' + r.new + ' ' + r.applied + ' ' + (r.primary || '') + ' ' + (r.old_module || '') + ' ' + (r.module || '') + ' ' + (r.applied_module || '')).toLowerCase();
        if (hay.indexOf(q) === -1) continue;
      }
      total++;
      if (hits.length < 200) hits.push(r);
    }
    statusEl.textContent = total.toLocaleString() + ' matching file' + (total === 1 ? '' : 's') +
      (total > 200 ? ' (showing first 200)' : '') + ' of ' + rows.length.toLocaleString();
    var html = '<div class="table-wrap"><table><thead><tr><th>Project</th><th>Old path (obfuscated)</th><th>Final path (applied)</th><th>Reader path (Stage 2b)</th><th>Primary declaration</th><th>Method</th></tr></thead><tbody>';
    hits.forEach(function (r) {
      var src = '';
      var newNoExt = (r.new || '').replace(/\.lean$/, '');
      src = ' <a class="small" href="' + ROOT + 'source.html?project=' + encodeURIComponent(r.project) + '&file=' + encodeURIComponent(r.old) + '">source</a>' +
            ' · <a class="small" href="' + ROOT + 'docs/' + encodeURIComponent(r.project) + '/' + newNoExt.split('/').map(encodeURIComponent).join('/') + '.html">docs</a>';
      html += '<tr><td>' + esc(r.project) + '</td>' +
        '<td><code>' + esc(r.old) + '</code>' + src + '</td>' +
        '<td><code>' + esc(r.applied) + '</code><div class="small muted">source/' + esc(r.project) + '/src/' + esc(r.applied) + '</div></td>' +
        '<td><code>' + esc(r.new) + '</code></td>' +
        '<td class="small">' + (r.primary ? esc(r.primary) + ' <span class="pill">' + esc(r.kind || '') + '</span>' : '<span class="muted">—</span>') + '</td>' +
        '<td class="small muted">' + esc(r.method) + '</td></tr>';
    });
    html += '</tbody></table></div>';
    resultsEl.innerHTML = html;
  }
  function load() {
    statusEl.textContent = 'Loading file and module map (100,481 files)…';
    return gzText(ROOT + 'data/filenames.jsonl.gz').then(function (text) {
      var lines = text.split('\n');
      var arr = [];
      var projects = new Set();
      for (var i = 0; i < lines.length; i++) {
        if (!lines[i]) continue;
        var r = JSON.parse(lines[i]);
        arr.push({ project: r.p, old: r.o, new: r.n, module: r.m, old_module: r.om, primary: r.d, kind: r.k, method: r.t, applied: r.a, applied_module: r.am });
        projects.add(r.p);
      }
      arr.sort(function (a, b) { return a.project.localeCompare(b.project) || a.old.localeCompare(b.old); });
      rows = arr;
      Array.from(projects).sort().forEach(function (p) {
        var o = document.createElement('option');
        o.value = p; o.textContent = p;
        projEl.appendChild(o);
      });
      var q0 = new URLSearchParams(location.search).get('q');
      if (q0) qEl.value = q0;
      render();
    }).catch(function (e) {
      statusEl.textContent = 'Could not load filename map: ' + e.message;
    });
  }
  qEl.addEventListener('input', function () { clearTimeout(qEl._t); qEl._t = setTimeout(render, 160); });
  projEl.addEventListener('change', render);
  load();
})();
