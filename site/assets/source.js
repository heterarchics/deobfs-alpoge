/* All-project Lean source viewer for the docs site.
 * Lazy-loads a per-file source shard (docstringed source + declarations) and
 * renders syntax-highlighted lines with an optional readable-name overlay.
 */
(function () {
  var DC = window.DocsCommon;
  if (!DC) return;
  var body = document.body;
  var welcome = document.getElementById('sourceWelcome');
  var app = document.getElementById('sourceApp');
  var titleEl = document.getElementById('srcTitle');
  var subEl = document.getElementById('srcSub');
  var crumbsEl = document.getElementById('srcCrumbs');
  var docsLink = document.getElementById('srcDocsLink');
  var filenameLink = document.getElementById('srcFilenameLink');
  var overlayEl = document.getElementById('srcOverlay');
  var wrapEl = document.getElementById('srcWrap');
  var lineJump = document.getElementById('srcLineJump');
  var statusEl = document.getElementById('srcStatus');
  var codeEl = document.getElementById('srcCode');
  var declsEl = document.getElementById('srcDecls');
  var leafCache = {};
  var current = null;
  var currentLeaf = {};
  var currentLine = null;
  var loadSeq = 0;

  function esc(s) { return DC.esc(s); }
  function setStatus(t) { statusEl.textContent = t || ''; }

  function loadLeafMap(project) {
    if (leafCache[project]) return leafCache[project];
    var p = DC.fetchGzJson(DC.ROOT + 'data/docs/leafmaps/' + encodeURIComponent(project) + '.json.gz')
      .catch(function () { return {}; });
    leafCache[project] = p;
    return p;
  }

  function localLeafMap(base, decls) {
    var local = {}, conflict = {};
    for (var i = 0; i < (decls || []).length; i++) {
      var d = decls[i]; // [line, kind, anchor, newName, oldFull]
      var oldLeaf = String(d[4] || '').split('.').pop();
      if (!/^[wv]\d{4,}$/.test(oldLeaf)) continue;
      var newLeaf = String(d[3] || '').split('.').pop();
      if (local[oldLeaf] && local[oldLeaf] !== newLeaf) conflict[oldLeaf] = true;
      else local[oldLeaf] = newLeaf;
    }
    var out = {};
    for (var k in base) if (Object.prototype.hasOwnProperty.call(base, k)) out[k] = base[k];
    for (var k2 in local) if (!conflict[k2] && !Object.prototype.hasOwnProperty.call(out, k2)) out[k2] = local[k2];
    return out;
  }

  function renderCode(lineNo) {
    if (!current) return;
    var text = current.data.t || '';
    var lines = text.split('\n');
    var leafMap = overlayEl.checked ? currentLeaf : null;
    var st = { block: 0 };
    var out = [];
    for (var i = 0; i < lines.length; i++) {
      var inner = window.LeanHL.highlightLine(lines[i], st, leafMap);
      out.push('<div class="line' + (i === 0 ? ' first' : '') + '" id="L' + (i + 1) + '"><span class="lnum">' + (i + 1) +
        '</span><span class="lc">' + inner + '</span></div>');
    }
    codeEl.innerHTML = out.join('');
    codeEl.classList.toggle('wrap', wrapEl.checked);
    if (lineNo) scrollToLine(lineNo);
    codeEl.scrollTop = lineNo ? codeEl.scrollTop : 0;
  }

  function scrollToLine(n) {
    var el = document.getElementById('L' + n);
    Array.prototype.forEach.call(codeEl.querySelectorAll('.line.sel'), function (x) { x.classList.remove('sel'); });
    if (!el) return;
    el.classList.add('sel');
    // keep the line centred in the code pane
    var top = el.offsetTop - codeEl.clientHeight / 2 + el.offsetHeight / 2;
    codeEl.scrollTop = Math.max(0, top);
    currentLine = n;
    if (lineJump) lineJump.value = n;
  }

  function renderDecls() {
    if (!current || !declsEl) return;
    var decls = current.data.d || [];
    if (!decls.length) {
      declsEl.innerHTML = '<div class="src-decls-head">Declarations</div><div class="small muted">This file has no declarations.</div>';
      return;
    }
    var html = '<div class="src-decls-head">Declarations in this file <span class="count">' + decls.length + '</span></div>';
    for (var i = 0; i < decls.length; i++) {
      var d = decls[i]; // [line, kind, anchor, newName, oldFull]
      var href = DC.docUrl(current.project, current.data.n, d[2]);
      html += '<div class="src-decl">' +
        '<button type="button" class="jump" data-line="' + esc(d[0]) + '" title="Jump to line ' + esc(d[0]) + '">L' + esc(d[0]) + '</button>' +
        '<span class="kind-pill kind-' + esc(d[1]) + '">' + esc(d[1]) + '</span>' +
        '<a class="sd-decl-name" href="' + esc(href) + '">' + esc(d[3]) + '</a>' +
        '<code class="sd-decl-old">' + esc(d[4]) + '</code>' +
        '</div>';
    }
    declsEl.innerHTML = html;
  }

  function open(project, oldPath, line, opts) {
    var MODS = DC.getModules();
    if (!MODS || !MODS.byProj[project]) {
      setStatus('Unknown project: ' + project);
      return;
    }
    var fileList = MODS.byProj[project];
    var row = null;
    for (var i = 0; i < fileList.length; i++) if (fileList[i].o === oldPath) { row = fileList[i]; break; }
    if (!row) {
      setStatus('File not found in ' + project + ': ' + oldPath);
      return;
    }
    welcome.hidden = true;
    app.hidden = false;
    var seq = ++loadSeq;
    currentLine = line || null;
    setStatus('Loading ' + row.n + '…');
    var shardUrl = DC.ROOT + 'data/src/' + encodeURIComponent(project) + '/' +
      oldPath.split('/').map(encodeURIComponent).join('/') + '.json.gz';
    Promise.all([DC.fetchGzJson(shardUrl), loadLeafMap(project)]).then(function (res) {
      if (seq !== loadSeq) return;
      var data = res[0], leaf = res[1];
      current = { project: project, old: oldPath, proposed: row.n, data: data };
      currentLeaf = localLeafMap(leaf || {}, data.d || []);
      document.title = row.n + ' · source · Deobfs Alpöge';
      titleEl.textContent = row.n;
      var nDecl = (data.d || []).length;
      var nLines = (data.t || '').split('\n').length;
      subEl.innerHTML = 'old path <code>' + esc(oldPath) + '</code> · proposed module <code>' + esc(row.m) +
        '</code> · ' + nLines.toLocaleString() + ' lines · ' + nDecl.toLocaleString() + ' declarations';
      crumbsEl.innerHTML = '<a href="' + esc(DC.ROOT + 'docs/index.html') + '">Docs</a><span class="sep">/</span>' +
        '<a href="' + esc(DC.ROOT + 'docs/' + encodeURIComponent(project) + '/index.html') + '">' + esc(project) + '</a>' +
        '<span class="sep">/</span><span class="current">' + esc(row.n) + '</span>';
      docsLink.href = DC.docUrl(project, row.n, '');
      filenameLink.href = DC.ROOT + 'filenames.html?q=' + encodeURIComponent(row.n);
      lineJump.max = String(Math.max(1, nLines));
      lineJump.value = line || '';
      renderCode(line || null);
      renderDecls();
      DC.setActive(project, oldPath, true);
      DC.setProject(project);
      setStatus('Loaded.');
      var params = '?project=' + encodeURIComponent(project) + '&file=' + encodeURIComponent(oldPath) + (line ? '&line=' + line : '');
      try { history.replaceState(null, '', location.pathname + params); } catch (e) {}
    }).catch(function (e) {
      if (seq !== loadSeq) return;
      setStatus('Could not load source: ' + e.message);
      app.hidden = true;
      welcome.hidden = false;
    });
  }

  function init() {
    overlayEl.addEventListener('change', function () { renderCode(currentLine); });
    wrapEl.addEventListener('change', function () { codeEl.classList.toggle('wrap', wrapEl.checked); });
    lineJump.addEventListener('change', function () {
      var n = parseInt(lineJump.value, 10);
      if (n && current) scrollToLine(n);
    });
    codeEl.addEventListener('keydown', function (ev) {
      if (ev.key === 'ArrowDown' || ev.key === 'ArrowUp') {
        ev.preventDefault();
        var n = (currentLine || 1) + (ev.key === 'ArrowDown' ? 1 : -1);
        if (current) {
          var max = (current.data.t || '').split('\n').length;
          scrollToLine(Math.max(1, Math.min(max, n)));
        }
      }
    });
    declsEl.addEventListener('click', function (ev) {
      var b = ev.target.closest('.jump');
      if (b) scrollToLine(parseInt(b.getAttribute('data-line'), 10));
    });
    document.addEventListener('docs:select-file', function (ev) {
      if (!ev.detail) return;
      var p = ev.detail.project, o = ev.detail.old;
      if (current && current.project === p && current.old === o) return;
      open(p, o, null);
    });
    document.addEventListener('docs:project-change', function (ev) {
      var p = ev.detail && ev.detail.project;
      var MODS = DC.getModules();
      if (!p || !MODS || !MODS.byProj[p] || !MODS.byProj[p].length) return;
      if (current && current.project === p) return;
      open(p, MODS.byProj[p][0].o, null);
    });
    var params = new URLSearchParams(location.search);
    var legacyName = params.get('name');
    var project = params.get('project') || '';
    var file = params.get('file') || '';
    var line = parseInt(params.get('line') || '', 10) || null;
    if (!file && legacyName) {
      try { location.replace(DC.ROOT + 'docs/search.html?q=' + encodeURIComponent(legacyName)); return; } catch (e) {}
    }
    var MODS = DC.getModules();
    if (!project || !MODS.byProj[project]) project = MODS.byProj['project-13'] ? 'project-13' : MODS.projects[0];
    if (!file) {
      file = null;
      var rows = MODS.byProj[project] || [];
      for (var i = 0; i < rows.length; i++) {
        if (project === 'project-13' && rows[i].o === 'Q/M19235.lean') { file = rows[i].o; break; }
      }
      if (!file) file = rows.length ? rows[0].o : null;
    }
    if (!file) { welcome.innerHTML += '<p class="notice">No modules found.</p>'; return; }
    open(project, file, line);
  }

  DC.ready.then(init).catch(function (e) {
    setStatus('Could not load module index: ' + e.message);
  });
})();
