(function () {
  var ROOT = document.body.getAttribute('data-root') || '';
  var dataEl = document.getElementById('catalogue-data');
  if (!dataEl) return;
  var data = JSON.parse(dataEl.textContent);
  var rows = data.statements;
  var qEl = document.getElementById('catSearch');
  var areaEl = document.getElementById('catArea');
  var sortEl = document.getElementById('catSort');
  var body = document.getElementById('cat-body');
  var count = document.getElementById('cat-count');
  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }
  var areas = Array.from(new Set(rows.map(function (r) { return r.area; }))).sort();
  areas.forEach(function (a) {
    var o = document.createElement('option');
    o.value = a; o.textContent = a; areaEl.appendChild(o);
  });
  function render() {
    var q = (qEl.value || '').trim().toLowerCase();
    var area = areaEl.value;
    var sort = sortEl.value;
    var list = rows.filter(function (r) {
      if (area && r.area !== area) return false;
      if (q) {
        var hay = (r.name + ' ' + r.area + ' ' + r.statement + ' ' + r.projects.join(' ')).toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    });
    list.sort(function (a, b) {
      if (sort === 'rank') return a.rank - b.rank;
      if (sort === 'score') return b.score - a.score;
      if (sort === 'name') return a.name.localeCompare(b.name);
      if (sort === 'area') return a.area.localeCompare(b.area) || a.rank - b.rank;
      if (sort === 'confidence') return (b.confidence === 'high') - (a.confidence === 'high') || a.rank - b.rank;
      return a.rank - b.rank;
    });
    count.textContent = 'Showing ' + list.length + ' of ' + rows.length + ' statements';
    var html = '<table><thead><tr><th>#</th><th>Statement</th><th>Area</th><th>Score</th><th>Outline conf.</th><th>Projects</th><th>Proof reads</th></tr></thead><tbody>';
    list.forEach(function (r) {
      html += '<tr><td>' + r.rank + '</td>' +
        '<td><a href="' + ROOT + 'cards/' + encodeURIComponent(r.name) + '.html"><strong>' + esc(r.name) + '</strong></a>' +
        '<div class="small muted">' + esc(r.statement) + '</div></td>' +
        '<td><span class="pill area">' + esc(r.area) + '</span></td>' +
        '<td>' + Number(r.score).toFixed(2) + '</td>' +
        '<td>' + esc(r.confidence) + '</td>' +
        '<td>' + r.projects.map(function (p) { return '<a href="' + ROOT + 'dossiers/' + encodeURIComponent(p) + '.html">' + esc(p) + '</a>'; }).join('<br>') + '</td>' +
        '<td>' + r.proofs.map(function (p) { return '<a href="' + ROOT + 'proofs/' + encodeURIComponent(p) + '.html">' + esc(p.split('__')[0]) + '</a>'; }).join('<br>') + '</td></tr>';
    });
    html += '</tbody></table>';
    body.innerHTML = html;
  }
  qEl.addEventListener('input', function () { clearTimeout(qEl._t); qEl._t = setTimeout(render, 120); });
  areaEl.addEventListener('change', render);
  sortEl.addEventListener('change', render);
  render();
})();
