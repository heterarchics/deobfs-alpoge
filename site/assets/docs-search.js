/* Search page for the Deobfs Alpöge docs.
 * Tabs: declarations (global names index, or per-project occurrences),
 * modules (module index), docstrings (loads the 32 glossary shards on demand).
 */
(function () {
  var DC = window.DocsCommon;
  if (!DC) return;
  var qEl = document.getElementById('docsSearchQ');
  var form = document.getElementById('docsSearchPageForm');
  var tabs = Array.prototype.slice.call(document.querySelectorAll('.search-tabs button[data-tab]'));
  var projectSel = document.getElementById('docsSearchProject');
  var kindSel = document.getElementById('docsSearchKind');
  var oldChk = document.getElementById('docsSearchOld');
  var statusEl = document.getElementById('docsSearchStatus');
  var resultsEl = document.getElementById('docsSearchResults');
  if (!qEl || !resultsEl) return;

  var esc = DC.esc;
  var state = { tab: 'decls', project: '', kind: '', q: '', old: true };
  var token = 0;
  var KINDS = ['theorem', 'def', 'lemma', 'structure', 'abbrev', 'instance', 'inductive', 'class', 'example'];

  var TXT = null;
  var textPromise = null;
  var textProgress = 0;

  function setStatus(html) { if (statusEl) statusEl.innerHTML = html; }

  function termsOf(q) {
    return q.toLowerCase().trim().split(/\s+/).filter(Boolean);
  }

  function allTermsIn(hay, terms) {
    for (var i = 0; i < terms.length; i++) if (hay.indexOf(terms[i]) === -1) return false;
    return true;
  }

  function scoreName(nameLower, terms) {
    var q = terms.join(' ');
    if (nameLower === q) return 0;
    if (nameLower.indexOf(q) === 0) return 1;
    if (nameLower.indexOf(q) !== -1) return 2;
    var f = terms[0];
    if (nameLower.indexOf(f) === 0) return 3;
    if (nameLower.indexOf(f) !== -1) return 4;
    return 5;
  }
  function scoreModule(r, terms) {
    var q = terms.join(' ');
    var n = r.n.toLowerCase(), o = r.o.toLowerCase(), pd = (r.pd || '').toLowerCase();
    if (n === q || o === q) return 0;
    if (n.indexOf(q) === 0 || o.indexOf(q) === 0) return 1;
    if (n.indexOf(q) !== -1) return 2;
    if (pd.indexOf(q) !== -1) return 3;
    if (o.indexOf(q) !== -1) return 4;
    return 5;
  }

  function pushBucket(buckets, sc, item) {
    if (buckets[sc].length < 300) buckets[sc].push(item);
  }
  function flattenBuckets(buckets, cap) {
    var out = [];
    for (var s = 0; s < buckets.length && out.length < cap; s++) {
      for (var i = 0; i < buckets[s].length && out.length < cap; i++) out.push(buckets[s][i]);
    }
    return out;
  }

  function escReg(s) { return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'); }

  function highlightTerms(text, terms) {
    var lower = text.toLowerCase();
    var marks = [];
    terms.forEach(function (t) {
      if (!t) return;
      var pos = 0;
      while (true) {
        var j = lower.indexOf(t, pos);
        if (j === -1) break;
        marks.push([j, j + t.length]);
        pos = j + Math.max(1, t.length);
      }
    });
    if (!marks.length) return esc(text);
    marks.sort(function (a, b) { return a[0] - b[0] || b[1] - a[1]; });
    var merged = [];
    marks.forEach(function (m) {
      if (!merged.length || m[0] > merged[merged.length - 1][1]) merged.push([m[0], m[1]]);
      else merged[merged.length - 1][1] = Math.max(merged[merged.length - 1][1], m[1]);
    });
    var out = '', last = 0;
    merged.forEach(function (m) {
      out += esc(text.slice(last, m[0])) + '<mark>' + esc(text.slice(m[0], m[1])) + '</mark>';
      last = m[1];
    });
    out += esc(text.slice(last));
    return out;
  }
  function snippet(text, terms, width) {
    if (!text) return '';
    var lower = text.toLowerCase();
    var first = -1;
    for (var i = 0; i < terms.length; i++) {
      var j = lower.indexOf(terms[i]);
      if (j !== -1 && (first === -1 || j < first)) first = j;
    }
    if (first === -1) first = 0;
    var start = Math.max(0, first - 60);
    var end = Math.min(text.length, first + (width || 190));
    var s = (start > 0 ? '…' : '') + text.slice(start, end) + (end < text.length ? '…' : '');
    return highlightTerms(s, terms);
  }

  function declRowHtml(p, proposed, anchor, name, oldFull, ns, kind, oldRel, line, extraMeta) {
    var href = DC.docUrl(p, proposed, anchor);
    return '<a class="sr-item" href="' + esc(href) + '">' +
      '<div class="sr-name">' + esc(name) + '</div>' +
      '<div class="sr-meta"><span class="kind-pill kind-' + esc(kind) + '">' + esc(kind || '?') + '</span> ' +
      '<span class="sr-proj">' + esc(p) + '</span> · <code>' + esc(proposed) + '</code>' + (extraMeta ? ' · ' + extraMeta : '') + '</div>' +
      '<div class="sr-sub">old: <code>' + esc(oldFull) + '</code>' + (ns ? ' · ns ' + esc(ns) : '') +
      ' · old path <code>' + esc(oldRel) + '</code>' + (line ? ' · line ' + esc(line) : '') + '</div>' +
      '</a>';
  }
  function moduleRowHtml(r) {
    var href = DC.docUrl(r.p, r.n, '');
    return '<a class="sr-item" href="' + esc(href) + '">' +
      '<div class="sr-name">' + esc(r.n) + '</div>' +
      '<div class="sr-meta"><span class="kind-pill kind-' + esc(r.pk) + '">' + esc(r.pk || 'module') + '</span> ' +
      '<span class="sr-proj">' + esc(r.p) + '</span> · ' + (r.dc || '0') + ' decls · ' + (r.l || '?') + ' lines</div>' +
      '<div class="sr-sub">old path <code>' + esc(r.o) + '</code>' + (r.pd ? ' · primary declaration ' + esc(r.pd) : '') + '</div>' +
      '</a>';
  }

  // ---------------------------------------------------------------- loaders
  function ensureText() {
    if (TXT) return Promise.resolve(TXT);
    if (textPromise) return textPromise;
    textProgress = 0;
    setStatus('Loading 32 docstring shards (about 25 MB)…');
    var jobs = [];
    for (var s = 0; s < 32; s++) {
      (function (idx) {
        var name = 'g-' + String(idx).padStart(2, '0');
        var url = DC.ROOT + 'data/glossary_shards/' + name + '.jsonl.gz';
        jobs.push(DC.fetchGzText(url).then(function (text) {
          var lines = text.split('\n');
          var rows = [];
          for (var i = 0; i < lines.length; i++) {
            if (!lines[i]) continue;
            var o = JSON.parse(lines[i]);
            rows.push(o);
          }
          textProgress++;
          setStatus('Loaded docstring shards ' + textProgress + '/32…');
          return rows;
        }));
      })(s);
    }
    textPromise = Promise.all(jobs).then(function (parts) {
      var A = { u: [], s: [], m: [], sl: [], ml: [] };
      for (var p = 0; p < parts.length; p++) {
        var rows = parts[p];
        for (var i = 0; i < rows.length; i++) {
          var o = rows[i];
          A.u.push(o.u);
          A.s.push(o.s || ''); A.m.push(o.m || '');
          A.sl.push((o.s || '').toLowerCase()); A.ml.push((o.m || '').toLowerCase());
        }
      }
      TXT = A;
      return A;
    }).catch(function (e) {
      textPromise = null;
      throw e;
    });
    return textPromise;
  }

  // ---------------------------------------------------------------- searches
  function searchGlobalDecls(A, terms, kind, matchOld) {
    var buckets = [];
    for (var k = 0; k < 6; k++) buckets.push([]);
    var total = 0;
    var hasQ = terms.length > 0;
    for (var i = 0; i < A.n.length; i++) {
      if (kind && A.k[i] !== kind) continue;
      if (!hasQ) {
        total++;
        if (total <= 120) buckets[0].push(i);
        continue;
      }
      var hay;
      if (matchOld) hay = A.hl[i];
      else hay = (A.nl[i] + ' ' + A.ns[i] + ' ' + A.k[i] + ' ' + A.p[i] + ' ' + A.pr[i]).toLowerCase();
      if (!allTermsIn(hay, terms)) continue;
      total++;
      pushBucket(buckets, scoreName(A.nl[i], terms), i);
    }
    return { total: total, rows: flattenBuckets(buckets, 200), arrays: A, kind: 'global' };
  }

  function searchProjectDecls(A, terms, kind, matchOld) {
    var buckets = [];
    for (var k = 0; k < 6; k++) buckets.push([]);
    var total = 0;
    var hasQ = terms.length > 0;
    for (var i = 0; i < A.n.length; i++) {
      if (kind && A.k[i] !== kind) continue;
      if (!hasQ) {
        total++;
        if (total <= 120) buckets[0].push(i);
        continue;
      }
      var hay;
      if (matchOld) hay = A.hl[i];
      else hay = (A.nl[i] + ' ' + A.ns[i] + ' ' + A.k[i] + ' ' + A.pr[i] + ' ' + A.f[i]).toLowerCase();
      if (!allTermsIn(hay, terms)) continue;
      total++;
      pushBucket(buckets, scoreName(A.nl[i], terms), i);
    }
    return { total: total, rows: flattenBuckets(buckets, 200), arrays: A, kind: 'project', project: state.project };
  }

  function renderGlobalDecls(res, terms) {
    var A = res.arrays;
    var html = '';
    res.rows.forEach(function (i) {
      html += declRowHtml(A.p[i], A.pr[i], 'u' + A.u[i], A.n[i], A.o[i], A.ns[i], A.k[i], A.f[i], A.l[i],
        (A.occ[i] ? A.occ[i] + ' occurrences' : ''));
    });
    return html;
  }
  function renderProjectDecls(res, terms) {
    var A = res.arrays;
    var html = '';
    res.rows.forEach(function (i) {
      var anchor = A.anchor[i] || (A.u[i] >= 0 ? 'u' + A.u[i] : 'd' + A.id[i]);
      html += declRowHtml(res.project, A.pr[i], anchor, A.n[i], A.o[i], A.ns[i], A.k[i], A.f[i], A.l[i], '');
    });
    return html;
  }

  function searchModules(terms, kind) {
    var MODS = DC.getModules();
    if (!MODS) return { total: 0, rows: [] };
    var buckets = [];
    for (var k = 0; k < 6; k++) buckets.push([]);
    var total = 0;
    var hasQ = terms.length > 0;
    for (var i = 0; i < MODS.all.length; i++) {
      var r = MODS.all[i];
      if (state.project && r.p !== state.project) continue;
      if (kind && r.pk !== kind) continue;
      if (!hasQ) {
        total++;
        if (total <= 120) buckets[0].push(r);
        continue;
      }
      var hay = r.h;
      if (!state.old) hay = (r.n + ' ' + r.pd + ' ' + r.pk + ' ' + r.p).toLowerCase();
      if (!allTermsIn(hay, terms)) continue;
      total++;
      pushBucket(buckets, scoreModule(r, terms), r);
    }
    return { total: total, rows: flattenBuckets(buckets, 200) };
  }

  function searchText(A, terms) {
    var buckets = [];
    for (var k = 0; k < 6; k++) buckets.push([]);
    var total = 0;
    var hasQ = terms.length > 0;
    var occ = null;
    // project filtering / links are handled by caller after loading occurrences
    return { buckets: buckets, hasQ: hasQ };
  }

  async function runTextSearch(terms) {
    var names = await DC.loadNames();
    var occ = null;
    if (state.project) occ = await DC.loadProjectDecls(state.project);
    var TXT2 = await ensureText();
    var buckets = [];
    for (var k = 0; k < 6; k++) buckets.push([]);
    var total = 0;
    var hasQ = terms.length > 0;
    for (var i = 0; i < TXT2.u.length; i++) {
      var uid = TXT2.u[i];
      if (occ && !occ.byUid.has(uid)) continue;
      var ni = -1;
      if (occ) ni = occ.byUid.get(uid);
      else ni = DC.binSearchUid(names.u, uid);
      if (ni === -1) continue;
      var kind = occ ? occ.k[ni] : names.k[ni];
      if (state.kind && kind !== state.kind) continue;
      if (!hasQ) {
        total++;
        if (total <= 120) buckets[0].push(uid);
        continue;
      }
      var hay = TXT2.sl[i] + ' ' + TXT2.ml[i];
      if (!allTermsIn(hay, terms)) continue;
      total++;
      var sc = 4;
      if (TXT2.sl[i].indexOf(terms[0]) !== -1) sc = 2;
      if (TXT2.sl[i].indexOf(terms.join(' ')) !== -1) sc = 1;
      pushBucket(buckets, sc, uid);
      if (total >= 1500) break;
    }
    var names2 = names;
    // Build uid->text index map once for snippet lookup
    if (!TXT.byUid) {
      TXT.byUid = new Map();
      for (var z = 0; z < TXT.u.length; z++) TXT.byUid.set(TXT.u[z], z);
    }
    var html = '';
    flattenBuckets(buckets, 200).forEach(function (uid) {
      var ti = TXT.byUid.get(uid);
      var ni, rowP, rowPr, rowN, rowO, rowNS, rowK, rowF, rowL, anchor;
      if (occ) {
        ni = occ.byUid.get(uid);
        rowP = state.project; rowPr = occ.pr[ni]; rowN = occ.n[ni]; rowO = occ.o[ni];
        rowNS = occ.ns[ni]; rowK = occ.k[ni]; rowF = occ.f[ni]; rowL = occ.l[ni];
        anchor = occ.anchor[ni] || (uid >= 0 ? 'u' + uid : 'd' + occ.id[ni]);
      } else {
        ni = DC.binSearchUid(names2.u, uid);
        rowP = names2.p[ni]; rowPr = names2.pr[ni]; rowN = names2.n[ni]; rowO = names2.o[ni];
        rowNS = names2.ns[ni]; rowK = names2.k[ni]; rowF = names2.f[ni]; rowL = names2.l[ni];
        anchor = 'u' + uid;
      }
      var st = ti !== undefined ? TXT.s[ti] : '';
      var me = ti !== undefined ? TXT.m[ti] : '';
      var extra = st ? '<div class="sr-snippet">' + snippet(st, terms, 210) + '</div>' : '';
      var href = DC.docUrl(rowP, rowPr, anchor);
      html += '<a class="sr-item" href="' + esc(href) + '">' +
        '<div class="sr-name">' + esc(rowN) + '</div>' +
        '<div class="sr-meta"><span class="kind-pill kind-' + esc(rowK) + '">' + esc(rowK || '?') + '</span> ' +
        '<span class="sr-proj">' + esc(rowP) + '</span> · <code>' + esc(rowPr) + '</code></div>' +
        extra +
        '<div class="sr-sub">old: <code>' + esc(rowO) + '</code>' + (rowNS ? ' · ns ' + esc(rowNS) : '') +
        ' · old path <code>' + esc(rowF) + '</code>' + (rowL ? ' · line ' + esc(rowL) : '') + '</div>' +
        '</a>';
    });
    return { total: total, html: html };
  }

  function renderDeclsTab() {
    var my = ++token;
    var terms = termsOf(state.q);
    if (state.project) {
      setStatus('Loading declarations for ' + esc(state.project) + '…');
      DC.loadProjectDecls(state.project).then(function (A) {
        if (my !== token) return;
        var res = searchProjectDecls(A, terms, state.kind, state.old);
        setStatus(res.total.toLocaleString() + ' matching declaration' + (res.total === 1 ? '' : 's') +
          (terms.length ? '' : ' (showing first ' + Math.min(120, res.total).toLocaleString() + ')') +
          (res.total > 200 ? ' — showing top 200' : ''));
        resultsEl.innerHTML = res.rows.length ? renderProjectDecls(res, terms) : '<div class="search-empty">No declarations match. Try a different query, project or kind.</div>';
      }).catch(function (e) {
        if (my !== token) return;
        setStatus('Could not load project declarations: ' + esc(e.message));
      });
    } else {
      setStatus(state.q ? 'Loading declaration name index…' : 'Loading 358,842 declaration names…');
      DC.loadNames().then(function (A) {
        if (my !== token) return;
        var res = searchGlobalDecls(A, terms, state.kind, state.old);
        setStatus(res.total.toLocaleString() + ' matching declaration' + (res.total === 1 ? '' : 's') +
          (terms.length ? '' : ' (showing first 120)') +
          (res.total > 200 ? ' — showing top 200' : ''));
        resultsEl.innerHTML = res.rows.length ? renderGlobalDecls(res, terms) : '<div class="search-empty">No declarations match. Try a different query or kind.</div>';
      }).catch(function (e) {
        if (my !== token) return;
        setStatus('Could not load name index: ' + esc(e.message));
      });
    }
  }

  function renderModulesTab() {
    var my = ++token;
    var terms = termsOf(state.q);
    DC.ready.then(function () {
      if (my !== token) return;
      var res = searchModules(terms, state.kind);
      setStatus(res.total.toLocaleString() + ' matching module' + (res.total === 1 ? '' : 's') +
        (terms.length ? '' : ' (showing first 120)') + (res.total > 200 ? ' — showing top 200' : ''));
      var html = '';
      res.rows.forEach(function (r) { html += moduleRowHtml(r); });
      resultsEl.innerHTML = html || '<div class="search-empty">No modules match.</div>';
    }).catch(function (e) {
      if (my !== token) return;
      setStatus('Could not load module index: ' + esc(e.message));
    });
  }

  function renderTextTab() {
    var my = ++token;
    var terms = termsOf(state.q);
    setStatus('Loading docstring index…');
    runTextSearch(terms).then(function (res) {
      if (!res || my !== token) return;
      setStatus(res.total.toLocaleString() + ' matching declaration' + (res.total === 1 ? '' : 's') +
        (terms.length ? '' : ' (showing first 120)') + (res.total > 200 ? ' — showing top 200' : ''));
      resultsEl.innerHTML = res.html || '<div class="search-empty">No docstrings match.</div>';
    }).catch(function (e) {
      if (my !== token) return;
      setStatus('Could not load docstring shards: ' + esc(e.message));
    });
  }

  var FILES = null, filesPromise = null;
  function loadFiles() {
    if (FILES) return Promise.resolve(FILES);
    if (filesPromise) return filesPromise;
    filesPromise = DC.fetchGzText(DC.ROOT + 'data/filenames.jsonl.gz').then(function (text) {
      var out = [];
      var lines = text.split('\n');
      for (var i = 0; i < lines.length; i++) {
        if (!lines[i]) continue;
        var r = JSON.parse(lines[i]);
        out.push({ p: r.p, o: r.o, n: r.n, m: r.m, om: r.om, d: r.d, k: r.k, t: r.t,
          h: ([r.o, r.n, r.m, r.om, r.d, r.k].join(' ')).toLowerCase() });
      }
      FILES = out;
      return out;
    });
    return filesPromise;
  }
  function renderFilesTab() {
    var my = ++token;
    var terms = termsOf(state.q);
    setStatus('Loading file index…');
    loadFiles().then(function (rows) {
      if (my !== token) return;
      var hits = [], total = 0;
      for (var i = 0; i < rows.length; i++) {
        var r = rows[i];
        if (state.project && r.p !== state.project) continue;
        if (state.kind && r.k !== state.kind) continue;
        var hay = state.old ? r.h : ([r.n, r.m, r.d, r.k, r.p].join(' ')).toLowerCase();
        if (!allTermsIn(hay, terms)) continue;
        total++;
        if (hits.length < 200) hits.push(r);
      }
      setStatus(total.toLocaleString() + ' matching file' + (total === 1 ? '' : 's') + (terms.length ? '' : ' (showing first 120)') + (total > 200 ? ' — showing top 200' : ''));
      var html = '';
      hits.forEach(function (r) {
        var href = DC.docUrl(r.p, r.n, '');
        var src = DC.sourceUrl(r.p, r.o, '');
        html += '<div class="sr-item"><div class="sr-name">' + esc(r.n) + '</div>' +
          '<div class="sr-meta"><span class="sr-proj">' + esc(r.p) + '</span> · ' +
          (r.d ? '<span class="kind-pill kind-' + esc(r.k || '') + '">' + esc(r.k || '') + '</span> ' + esc(r.d) : '<span class="muted">—</span>') +
          ' · <a href="' + esc(href) + '">docs</a> · <a href="' + esc(src) + '">source</a></div>' +
          '<div class="sr-sub">old path <code>' + esc(r.o) + '</code> · proposed module <code>' + esc(r.m) + '</code></div></div>';
      });
      resultsEl.innerHTML = html || '<div class="search-empty">No files match.</div>';
    }).catch(function (e) {
      if (my !== token) return;
      setStatus('Could not load file index: ' + esc(e.message));
    });
  }
  var PAGES = null, pagesPromise = null;
  function loadPages() {
    if (PAGES) return Promise.resolve(PAGES);
    if (pagesPromise) return pagesPromise;
    pagesPromise = fetch(DC.ROOT + 'data/search-index.json').then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.json();
    }).then(function (arr) {
      for (var i = 0; i < arr.length; i++) arr[i].h = ((arr[i].t || '') + ' ' + (arr[i].x || '') + ' ' + (arr[i].k || '')).toLowerCase();
      PAGES = arr;
      return arr;
    });
    return pagesPromise;
  }
  function renderPagesTab() {
    var my = ++token;
    var terms = termsOf(state.q);
    loadPages().then(function (rows) {
      if (my !== token) return;
      var hits = [], total = 0;
      for (var i = 0; i < rows.length; i++) {
        if (!allTermsIn(rows[i].h, terms)) continue;
        total++;
        if (hits.length < 200) hits.push(rows[i]);
      }
      setStatus(total.toLocaleString() + ' matching page entr' + (total === 1 ? 'y' : 'ies') + (terms.length ? '' : ' (showing first 120)'));
      var html = '';
      hits.forEach(function (r) {
        html += '<a class="sr-item" href="' + esc(DC.ROOT + r.u) + '">' +
          '<div class="sr-name">' + esc(r.t) + '</div>' +
          '<div class="sr-meta">' + esc(r.k || '') + '</div>' +
          '<div class="sr-snippet">' + esc((r.x || '').slice(0, 240)) + '</div></a>';
      });
      resultsEl.innerHTML = html || '<div class="search-empty">No pages match.</div>';
    }).catch(function (e) {
      if (my !== token) return;
      setStatus('Could not load page index: ' + esc(e.message));
    });
  }

  function runSearch() {
    state.q = qEl.value;
    if (state.tab === 'modules') renderModulesTab();
    else if (state.tab === 'text') renderTextTab();
    else if (state.tab === 'files') renderFilesTab();
    else if (state.tab === 'pages') renderPagesTab();
    else renderDeclsTab();
    syncURL();
  }
  function syncURL() {
    var p = new URLSearchParams();
    if (state.q) p.set('q', state.q);
    if (state.tab !== 'decls') p.set('tab', state.tab);
    if (state.project) p.set('project', state.project);
    if (state.kind) p.set('kind', state.kind);
    if (!state.old) p.set('old', '0');
    var s = p.toString();
    try { history.replaceState(null, '', location.pathname + (s ? '?' + s : '')); } catch (e) {}
  }
  function updateTabButtons() {
    tabs.forEach(function (b) { b.classList.toggle('active', b.getAttribute('data-tab') === state.tab); });
  }

  // ---------------------------------------------------------------- init
  DC.ready.then(function () {
    var MODS = DC.getModules();
    MODS.projects.forEach(function (p) {
      var o = document.createElement('option');
      o.value = p;
      o.textContent = p + ' (' + (MODS.byProj[p] || []).length.toLocaleString() + ')';
      projectSel.appendChild(o);
    });
    KINDS.forEach(function (k) {
      var o = document.createElement('option');
      o.value = k; o.textContent = k;
      kindSel.appendChild(o);
    });
    var params = new URLSearchParams(location.search);
    state.q = params.get('q') || '';
    state.tab = params.get('tab') || 'decls';
    if (['decls', 'modules', 'text', 'files', 'pages'].indexOf(state.tab) === -1) state.tab = 'decls';
    state.project = params.get('project') || '';
    state.kind = params.get('kind') || '';
    state.old = params.get('old') !== '0';
    qEl.value = state.q;
    if (state.project && MODS.byProj[state.project]) projectSel.value = state.project;
    if (state.kind) kindSel.value = state.kind;
    oldChk.checked = state.old;
    updateTabButtons();
    qEl.addEventListener('input', function () {
      clearTimeout(qEl._t);
      qEl._t = setTimeout(runSearch, 160);
    });
    if (form) form.addEventListener('submit', function (ev) { ev.preventDefault(); runSearch(); qEl.blur(); });
    tabs.forEach(function (b) {
      b.addEventListener('click', function () {
        state.tab = b.getAttribute('data-tab');
        updateTabButtons();
        runSearch();
      });
    });
    projectSel.addEventListener('change', function () { state.project = projectSel.value; runSearch(); });
    kindSel.addEventListener('change', function () { state.kind = kindSel.value; runSearch(); });
    oldChk.addEventListener('change', function () { state.old = oldChk.checked; runSearch(); });
    runSearch();
  }).catch(function (e) {
    setStatus('Could not load module index: ' + esc(e.message));
  });
})();
