(function () {
  var ROOT = document.body.getAttribute('data-root') || '';
  var sel = document.getElementById('targetSelect');
  var cyEl = document.getElementById('cy');
  var infoEl = document.getElementById('targetInfo');
  var detailEl = document.getElementById('nodeDetail');
  var searchEl = document.getElementById('graphSearch');
  var searchBtn = document.getElementById('graphSearchBtn');
  var searchStatus = document.getElementById('graphSearchStatus');
  var fitBtn = document.getElementById('graphFitBtn');
  var labelToggle = document.getElementById('graphLabels');
  var downloadLink = document.getElementById('graphDownload');
  var loadStatus = document.getElementById('graphStatus');
  if (!sel || !cyEl) return;
  var cy = null, manifest = [], cardSet = new Set(), labelsOn = true, current = null;
  var KIND_COLORS = {
    theorem: '#2a5d9e', lemma: '#3b7f5f', def: '#8c2f39', structure: '#7a3b9f',
    class: '#7a3b9f', inductive: '#7a3b9f', abbrev: '#a86a2c', instance: '#a86a2c',
    example: '#6b7a86'
  };
  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }
  function styleFor(showLabels) {
    var dark = document.documentElement.dataset.theme === 'dark';
    var labelColor = dark ? '#c9d3dd' : '#2b3440';
    var style = [
      { selector: 'node', style: {
        'width': 14, 'height': 14, 'background-color': '#5f6c78',
        'border-width': 1, 'border-color': dark ? '#55606c' : '#a9a294',
        'label': showLabels ? 'data(label)' : '',
        'font-size': 7, 'font-family': 'ui-monospace, Menlo, Consolas, monospace',
        'text-valign': 'bottom', 'text-halign': 'center', 'text-max-width': '140px',
        'text-wrap': 'wrap', 'color': labelColor, 'text-margin-y': 2,
        'min-zoomed-font-size': showLabels ? 0 : 10
      }},
      { selector: 'node.k-theorem', style: { 'background-color': KIND_COLORS.theorem } },
      { selector: 'node.k-lemma', style: { 'background-color': KIND_COLORS.lemma } },
      { selector: 'node.k-def', style: { 'background-color': KIND_COLORS.def } },
      { selector: 'node.k-structure', style: { 'background-color': KIND_COLORS.structure } },
      { selector: 'node.k-class', style: { 'background-color': KIND_COLORS.class } },
      { selector: 'node.k-inductive', style: { 'background-color': KIND_COLORS.inductive } },
      { selector: 'node.k-abbrev', style: { 'background-color': KIND_COLORS.abbrev } },
      { selector: 'node.k-instance', style: { 'background-color': KIND_COLORS.instance } },
      { selector: 'node.k-example', style: { 'background-color': KIND_COLORS.example } },
      { selector: 'node.root', style: { 'border-width': 3, 'border-color': '#e0a36b' } },
      { selector: 'node.hit', style: { 'border-width': 4, 'border-color': '#ff8c00' } },
      { selector: 'node:selected', style: { 'border-width': 4, 'border-color': '#ff5722' } },
      { selector: 'edge', style: {
        'width': 1, 'line-color': dark ? '#55606c' : '#b9b2a5',
        'target-arrow-color': dark ? '#55606c' : '#b9b2a5',
        'target-arrow-shape': 'triangle', 'arrow-scale': 0.7,
        'curve-style': 'bezier', 'opacity': 0.75
      }},
      { selector: 'edge:selected', style: { 'width': 2.5, 'line-color': '#ff5722', 'target-arrow-color': '#ff5722' } }
    ];
    return style;
  }
  function loadManifest() {
    return fetch(ROOT + 'data/targets.json').then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.json();
    }).then(function (data) {
      manifest = data.targets || data;
      (data.card_names || []).forEach(function (n) { cardSet.add(n); });
      var groups = new Map();
      manifest.forEach(function (t) {
        if (!groups.has(t.project)) groups.set(t.project, []);
        groups.get(t.project).push(t);
      });
      Array.from(groups.keys()).sort().forEach(function (p) {
        var og = document.createElement('optgroup');
        og.label = p;
        groups.get(p).forEach(function (t) {
          var o = document.createElement('option');
          o.value = t.id;
          o.textContent = t.statement + ' — ' + t.nodes_selected + ' nodes / ' + t.total_nodes + ' total' + (t.truncated ? ' (truncated)' : ' (complete)');
          og.appendChild(o);
        });
        sel.appendChild(og);
      });
      var want = new URLSearchParams(location.search).get('target') || data.default_target;
      if (!want || !manifest.some(function (t) { return t.id === want; })) want = manifest[0] && manifest[0].id;
      if (want) { sel.value = want; selectTarget(want); }
    });
  }
  function selectTarget(id) {
    loadStatus.textContent = 'Loading ' + id + '…';
    return fetch(ROOT + 'data/graph/' + id + '.json').then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.json();
    }).then(function (g) {
      current = g;
      render(g);
      loadStatus.textContent = '';
      try {
        var u = new URL(window.location.href);
        u.searchParams.set('target', id);
        history.replaceState(null, '', u);
      } catch (e) {}
    }).catch(function (e) {
      loadStatus.textContent = 'Could not load graph: ' + e.message;
    });
  }
  function render(g) {
    var roots = new Set(g.roots || []);
    var elements = [];
    var byDepth = new Map();
    g.nodes.forEach(function (n) {
      var kind = n.kind || 'other';
      var classes = 'k-' + kind.replace(/[^a-z0-9]/gi, '');
      if (roots.has(n.id)) classes += ' root';
      elements.push({
        group: 'nodes',
        data: {
          id: String(n.id), label: n.name || n.full || String(n.id), name: n.name || '',
          full: n.full || '', kind: kind, depth: n.depth == null ? 0 : n.depth,
          project: n.project || '', module: n.module || '', line: n.line || '',
          uid: n.uid, body_len: n.body_len
        },
        classes: classes
      });
      var d = n.depth == null ? 0 : n.depth;
      if (!byDepth.has(d)) byDepth.set(d, []);
      byDepth.get(d).push(n);
    });
    g.edges.forEach(function (e, i) {
      elements.push({ group: 'edges', data: { id: 'e' + i, source: String(e.src), target: String(e.dst), how: e.how || '' } });
    });
    if (cy) { cy.destroy(); cy = null; }
    cy = cytoscape({
      container: cyEl,
      elements: elements,
      style: styleFor(labelsOn),
      layout: { name: 'cose', animate: false, nodeRepulsion: 260000, idealEdgeLength: 90,
        edgeElasticity: 100, gravity: 70, numIter: 900, randomize: true, fit: true, padding: 24 },
      minZoom: 0.05, maxZoom: 4
    });
    cy.on('tap', 'node', function (evt) { showNode(evt.target); });
    cy.on('tap', 'edge', function (evt) { showEdge(evt.target); });
    cy.on('tap', function (evt) { if (evt.target === cy) { /* keep detail */ } });
    var t = manifest.find(function (x) { return x.id === g.target; });
    var rootNames = g.nodes.filter(function (n) { return roots.has(n.id); }).map(function (n) { return n.name || n.full || ('#' + n.id); });
    var info = '<div class="kv">';
    info += '<dt>Target</dt><dd><strong>' + esc(g.project) + ' · ' + esc(g.statement) + '</strong></dd>';
    info += '<dt>Nodes</dt><dd>' + g.nodes.length + ' shown of ' + g.total_nodes.toLocaleString() + (g.truncated ? ' <span class="pill warn">truncated to ' + g.node_cap + '</span>' : '') + '</dd>';
    info += '<dt>Edges</dt><dd>' + g.edges.length + ' shown of ' + g.total_edges.toLocaleString() + (g.truncated ? ' <span class="pill warn">capped at ' + g.edge_cap + '</span>' : '') + '</dd>';
    info += '<dt>Depth</dt><dd>max ' + g.depth_max + '</dd>';
    info += '<dt>Roots</dt><dd>' + (rootNames.length ? esc(rootNames.slice(0, 6).join(', ')) + (rootNames.length > 6 ? ' …' : '') : '—') + '</dd>';
    if (t && t.score != null) info += '<dt>Score</dt><dd>' + Number(t.score).toFixed(2) + ' / 5 (rank ' + t.rank + ')</dd>';
    info += '</div>';
    info += '<p class="small mt">';
    if (t && t.card) info += '<a href="' + ROOT + 'cards/' + encodeURIComponent(t.card) + '.html">Result card</a> · ';
    if (t && t.proof) info += '<a href="' + ROOT + 'proofs/' + encodeURIComponent(t.proof) + '.html">Proof reading</a> · ';
    info += '<a href="' + ROOT + 'data/graph/' + encodeURIComponent(g.target) + '.json" download>Download JSON</a></p>';
    if (g.truncated) info += '<div class="notice small">This subgraph is capped for display (600 nodes / 600 edges). It is the reading neighbourhood of the statement, not the full proof closure (' + g.total_nodes.toLocaleString() + ' nodes / ' + g.total_edges.toLocaleString() + ' edges). Full exports live in the graph package.</div>';
    infoEl.innerHTML = info;
    downloadLink.href = ROOT + 'data/graph/' + encodeURIComponent(g.target) + '.json';
    downloadLink.download = g.target + '.json';
    detailEl.innerHTML = '<p class="small muted">Click a node or an edge for details. Node colour = declaration kind; double-ring = a target root; arrow = uses (dependent → prerequisite).</p>';
    searchStatus.textContent = '';
    searchEl.value = '';
  }
  function showNode(node) {
    var d = node.data();
    var html = '<h3 class="detail-title">' + esc(d.label) + '</h3>';
    html += '<div><span class="pill">' + esc(d.kind) + '</span><span class="pill">' + esc(d.project) + '</span><span class="pill">depth ' + d.depth + '</span></div>';
    html += '<div class="kv mt">';
    html += '<dt>full name</dt><dd><span class="mono small">' + esc(d.full) + '</span></dd>';
    html += '<dt>module</dt><dd><span class="mono small">' + esc(d.module) + (d.line ? ':' + d.line : '') + '</span></dd>';
    if (d.uid != null) html += '<dt>uid</dt><dd>' + d.uid + '</dd>';
    if (d.body_len) html += '<dt>body</dt><dd>' + d.body_len + ' bytes</dd>';
    html += '</div><p class="small mt">';
    html += '<a href="' + ROOT + 'glossary.html?q=' + encodeURIComponent(d.label) + '">Glossary lookup</a> · ';
    html += '<a href="' + ROOT + 'dossiers/' + encodeURIComponent(d.project) + '.html">Project dossier</a>';
    if (d.project === 'project-13') html += ' · <a href="' + ROOT + 'source.html?name=' + encodeURIComponent(d.label) + '">Source viewer</a>';
    html += '</p>';
    detailEl.innerHTML = html;
  }
  function showEdge(edge) {
    var d = edge.data();
    var s = edge.source(), t = edge.target();
    detailEl.innerHTML = '<h3 class="detail-title">edge</h3><div class="kv">' +
      '<dt>from (dependent)</dt><dd class="mono small">' + esc(s.data('label')) + '</dd>' +
      '<dt>to (prerequisite)</dt><dd class="mono small">' + esc(t.data('label')) + '</dd>' +
      '<dt>how</dt><dd>' + esc(d.how || '—') + '</dd></div>' +
      '<p class="small muted mt">Edge direction: dependent → prerequisite (follow the arrow to see what a declaration uses).</p>';
  }
  function runSearch() {
    if (!cy) return;
    var q = (searchEl.value || '').trim().toLowerCase();
    cy.nodes().removeClass('hit');
    if (!q) { searchStatus.textContent = ''; return; }
    var hits = cy.nodes().filter(function (n) {
      return (n.data('label') || '').toLowerCase().indexOf(q) !== -1 || (n.data('full') || '').toLowerCase().indexOf(q) !== -1;
    });
    hits.addClass('hit');
    searchStatus.textContent = hits.length ? hits.length + ' node' + (hits.length === 1 ? '' : 's') + ' match' : 'No node matches';
    if (hits.length) {
      cy.fit(hits, 80);
      showNode(hits[0]);
    } else {
      cy.fit();
    }
  }
  sel.addEventListener('change', function () { selectTarget(sel.value); });
  searchEl.addEventListener('input', function () { clearTimeout(searchEl._t); searchEl._t = setTimeout(runSearch, 220); });
  searchBtn.addEventListener('click', runSearch);
  searchEl.addEventListener('keydown', function (e) { if (e.key === 'Enter') { e.preventDefault(); runSearch(); } });
  fitBtn.addEventListener('click', function () { if (cy) cy.fit(undefined, 26); });
  labelToggle.addEventListener('change', function () {
    labelsOn = labelToggle.checked;
    if (cy) cy.style(styleFor(labelsOn)).update();
  });
  if (loadStatus) loadStatus.textContent = 'Loading graph manifest…';
  loadManifest().catch(function (e) { if (loadStatus) loadStatus.textContent = 'Could not load target manifest: ' + e.message; });
})();
