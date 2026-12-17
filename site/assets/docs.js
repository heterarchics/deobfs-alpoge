/* Deobfs Alpöge docs shell: virtualised module sidebar, header search,
 * signature highlighting, project-table filter and shared data loaders.
 * Uses no network beyond same-origin static data files.
 */
(function () {
  var body = document.body;
  var ROOT = body.getAttribute('data-root') || '';
  var IS_SOURCE = body.getAttribute('data-sidebar-mode') === 'source';

  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }

  function fetchGzText(url) {
    if (!('DecompressionStream' in window)) {
      return Promise.reject(new Error('Gzip decompression is unavailable.'));
    }
    return fetch(url).then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + url);
      return r.arrayBuffer();
    }).then(function (buf) {
      var ds = new DecompressionStream('gzip');
      return new Response(new Blob([buf]).stream().pipeThrough(ds)).text();
    });
  }

  function fetchGzJson(url) {
    return fetchGzText(url).then(function (t) { return JSON.parse(t); });
  }

  function docUrl(project, proposed, anchor) {
    var p = proposed || '';
    if (/\.lean$/.test(p)) p = p.slice(0, -5);
    var enc = p.split('/').map(function (x) { return encodeURIComponent(x); }).join('/');
    return ROOT + 'docs/' + encodeURIComponent(project) + '/' + enc + '.html' + (anchor ? '#' + anchor : '');
  }
  function sourceUrl(project, oldPath, line) {
    return ROOT + 'source.html?project=' + encodeURIComponent(project) + '&file=' + encodeURIComponent(oldPath) + (line ? '&line=' + line : '');
  }

  // ---------------------------------------------------------------- module index
  var MODS = null;
  var modsPromise = null;
  var activeKey = (body.getAttribute('data-project') || '') + '|' + (body.getAttribute('data-file') || '');

  function loadModules() {
    if (modsPromise) return modsPromise;
    modsPromise = fetchGzText(ROOT + 'data/docs/modules.tsv.gz').then(function (text) {
      var lines = text.split('\n');
      var byProj = {};
      var all = [];
      for (var i = 0; i < lines.length; i++) {
        var l = lines[i];
        if (!l) continue;
        var f = l.split('\t');
        // p, o, n, m, dc, pk, pd, lines, bytes
        var row = { p: f[0], o: f[1], n: f[2], m: f[3], dc: f[4], pk: f[5], pd: f[6], l: f[7], b: f[8] };
        row.h = (row.n + ' ' + row.o + ' ' + row.pd + ' ' + row.m + ' ' + row.pk).toLowerCase();
        (byProj[row.p] = byProj[row.p] || []).push(row);
        all.push(row);
      }
      var projects = Object.keys(byProj).sort();
      MODS = { byProj: byProj, all: all, projects: projects };
      return MODS;
    });
    return modsPromise;
  }

  // ---------------------------------------------------------------- names index
  var NAMES = null;
  var namesPromise = null;
  function loadNames() {
    if (NAMES) return Promise.resolve(NAMES);
    if (namesPromise) return namesPromise;
    var A = { u: [], n: [], o: [], ns: [], k: [], p: [], f: [], pr: [], l: [], occ: [], nl: [], hl: [] };
    namesPromise = fetchGzText(ROOT + 'data/docs/names.tsv.gz').then(function (text) {
      var lines = text.split('\n');
      for (var i = 0; i < lines.length; i++) {
        var l = lines[i];
        if (!l) continue;
        var f = l.split('\t');
        // u, name, old, ns, kind, project, oldrel, proposed, line, nocc
        A.u.push(parseInt(f[0], 10));
        A.n.push(f[1] || ''); A.o.push(f[2] || ''); A.ns.push(f[3] || '');
        A.k.push(f[4] || ''); A.p.push(f[5] || ''); A.f.push(f[6] || '');
        A.pr.push(f[7] || ''); A.l.push(f[8] || ''); A.occ.push(f[9] || '');
        A.nl.push((f[1] || '').toLowerCase());
        A.hl.push(([f[1], f[2], f[3], f[4], f[5], f[6], f[7]].join(' ')).toLowerCase());
      }
      NAMES = A;
      return A;
    });
    return namesPromise;
  }

  function binSearchUid(arr, uid) {
    var lo = 0, hi = arr.length - 1;
    while (lo <= hi) {
      var mid = (lo + hi) >> 1;
      var v = arr[mid];
      if (v === uid) return mid;
      if (v < uid) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
  }

  // ---------------------------------------------------------------- per-project occurrence index
  var occPromises = {};
  function loadProjectDecls(project) {
    if (occPromises[project]) return occPromises[project];
    var p = fetchGzText(ROOT + 'data/docs/decls_' + encodeURIComponent(project) + '.tsv.gz').then(function (text) {
      var A = { u: [], id: [], n: [], o: [], ns: [], k: [], f: [], pr: [], l: [], anchor: [], nl: [], hl: [], byUid: new Map() };
      var lines = text.split('\n');
      for (var i = 0; i < lines.length; i++) {
        var l = lines[i]; if (!l) continue;
        var f = l.split('\t');
        // uid, id, name, old, ns, kind, oldrel, proposed, line
        var uid = parseInt(f[0], 10);
        A.u.push(isNaN(uid) ? -1 : uid); A.id.push(f[1] || '');
        A.n.push(f[2] || ''); A.o.push(f[3] || ''); A.ns.push(f[4] || '');
        A.k.push(f[5] || ''); A.f.push(f[6] || ''); A.pr.push(f[7] || ''); A.l.push(f[8] || ''); A.anchor.push(f[9] || '');
        A.nl.push((f[2] || '').toLowerCase());
        A.hl.push(([f[2], f[3], f[4], f[5], f[6], f[7]].join(' ')).toLowerCase());
        if (!isNaN(uid) && !A.byUid.has(uid)) A.byUid.set(uid, i);
      }
      return A;
    });
    occPromises[project] = p;
    return p;
  }

  // ---------------------------------------------------------------- sidebar
  var listEl = document.getElementById('docsModuleList');
  var filterEl = document.getElementById('docsModuleFilter');
  var selectEl = document.getElementById('docsProjectSelect');
  var countEl = document.getElementById('docsModuleCount');
  var ROW = 46;
  var sidebarItems = [];
  var drawQueued = false;

  function sidebarHref(row) {
    if (IS_SOURCE) return sourceUrl(row.p, row.o, '');
    return docUrl(row.p, row.n, '');
  }

  function drawSidebar() {
    if (!listEl) return;
    drawQueued = false;
    var st = listEl.scrollTop;
    var h = listEl.clientHeight || 600;
    var start = Math.max(0, Math.floor(st / ROW) - 4);
    var end = Math.min(sidebarItems.length, Math.ceil((st + h) / ROW) + 4);
    var html = '';
    for (var i = start; i < end; i++) {
      var r = sidebarItems[i];
      var key = r.p + '|' + r.o;
      html += '<a class="ml-item' + (key === activeKey ? ' active' : '') + '" style="top:' + (i * ROW) + 'px" href="' +
        esc(sidebarHref(r)) + '" data-project="' + esc(r.p) + '" data-old="' + esc(r.o) + '" title="' + esc(r.pd || r.n) + '">' +
        '<span class="ml-new">' + esc(r.n) + '</span>' +
        '<span class="ml-old">old: ' + esc(r.o) + ' · ' + esc(r.dc) + ' decls</span></a>';
    }
    if (!sidebarItems.length) {
      html = '<div class="ml-empty">No modules match this filter.</div>';
    }
    listEl.innerHTML = '<div class="ml-spacer" style="height:' + (sidebarItems.length * ROW) + 'px">' + html + '</div>';
  }
  function queueDraw() {
    if (drawQueued) return;
    drawQueued = true;
    window.requestAnimationFrame(drawSidebar);
  }
  function renderSidebar(scrollToActive) {
    if (!listEl || !MODS) return;
    var p = selectEl ? selectEl.value : '';
    var arr = MODS.byProj[p] || [];
    var q = (filterEl && filterEl.value || '').trim().toLowerCase();
    if (q) {
      var terms = q.split(/\s+/);
      sidebarItems = arr.filter(function (r) {
        for (var i = 0; i < terms.length; i++) if (r.h.indexOf(terms[i]) === -1) return false;
        return true;
      });
    } else {
      sidebarItems = arr;
    }
    if (countEl) {
      countEl.textContent = (q ? sidebarItems.length.toLocaleString() + ' of ' + arr.length.toLocaleString() : arr.length.toLocaleString()) + ' modules';
    }
    listEl.scrollTop = 0;
    drawSidebar();
    if (scrollToActive) {
      var idx = -1;
      for (var i = 0; i < sidebarItems.length; i++) {
        var r = sidebarItems[i];
        if (r.p + '|' + r.o === activeKey) { idx = i; break; }
      }
      if (idx >= 0) {
        listEl.scrollTop = Math.max(0, idx * ROW - ROW * 3);
        drawSidebar();
      }
    }
  }

  function initSidebar() {
    if (!listEl || !MODS) return;
    if (selectEl) {
      var want = body.getAttribute('data-project') || '';
      if (!want) { try { want = localStorage.getItem('docs-project') || ''; } catch (e) {} }
      if (!want || !MODS.byProj[want]) want = MODS.byProj['project-13'] ? 'project-13' : MODS.projects[0];
      MODS.projects.forEach(function (p) {
        var o = document.createElement('option');
        o.value = p;
        o.textContent = p + ' (' + ((MODS.byProj[p] || []).length).toLocaleString() + ')';
        selectEl.appendChild(o);
      });
      selectEl.value = want;
      selectEl.addEventListener('change', function () {
        try { localStorage.setItem('docs-project', selectEl.value); } catch (e) {}
        if (!IS_SOURCE) {
          // On docs pages the sidebar project selector is navigation: open the
          // project's module index (or stay if already inside that project).
          var p = selectEl.value;
          if (location.pathname.indexOf('/docs/' + p + '/') === -1) {
            location.href = ROOT + 'docs/' + encodeURIComponent(p) + '/index.html';
            return;
          }
        }
        renderSidebar(true);
        document.dispatchEvent(new CustomEvent('docs:project-change', { detail: { project: selectEl.value } }));
      });
    }
    var t = null;
    if (filterEl) filterEl.addEventListener('input', function () {
      clearTimeout(t);
      t = setTimeout(function () { renderSidebar(false); }, 100);
    });
    listEl.addEventListener('scroll', queueDraw, { passive: true });
    window.addEventListener('resize', queueDraw);
    listEl.addEventListener('click', function (ev) {
      var a = ev.target.closest('.ml-item');
      if (!a) return;
      var p = a.getAttribute('data-project'), o = a.getAttribute('data-old');
      activeKey = p + '|' + o;
      if (IS_SOURCE) {
        if (ev.button === 0 && !ev.metaKey && !ev.ctrlKey && !ev.shiftKey && !ev.altKey) {
          ev.preventDefault();
          document.dispatchEvent(new CustomEvent('docs:select-file', { detail: { project: p, old: o } }));
        }
      }
    });
    listEl.addEventListener('keydown', function (ev) {
      if (ev.key === 'Enter') {
        var a = listEl.querySelector('.ml-item.active') || listEl.querySelector('.ml-item');
        if (a) a.click();
      }
    });
    var toggle = document.getElementById('docsMenuToggle');
    if (toggle) toggle.addEventListener('click', function () { body.classList.toggle('sidebar-open'); });
  }

  function setActive(project, oldPath, scroll) {
    activeKey = project + '|' + oldPath;
    if (scroll) renderSidebar(true); else queueDraw();
  }
  function setProject(p, opts) {
    if (!selectEl || !MODS || !MODS.byProj[p]) return;
    selectEl.value = p;
    try { localStorage.setItem('docs-project', p); } catch (e) {}
    renderSidebar(!(opts && opts.noScroll));
  }

  // ---------------------------------------------------------------- header search
  var searchInput = document.getElementById('docsSearchInput');
  var searchDropdown = document.getElementById('docsSearchDropdown');
  var searchTimer = null;
  var searchSeq = 0;
  var dropdownSelected = -1;

  function topMatches(fields, q, limit, scoreFn) {
    var terms = q.toLowerCase().split(/\s+/).filter(Boolean);
    if (!terms.length) return [];
    var best = [];
    for (var i = 0; i < fields.hl.length; i++) {
      var hay = fields.hl[i];
      var ok = true;
      for (var t = 0; t < terms.length; t++) if (hay.indexOf(terms[t]) === -1) { ok = false; break; }
      if (!ok) continue;
      var sc = scoreFn(fields.nl[i], q, fields.oldl ? fields.oldl[i] : '');
      if (best.length < limit || sc < best[best.length - 1].sc) {
        var item = { idx: i, sc: sc };
        if (best.length === 0 || sc >= best[best.length - 1].sc) best.push(item);
        else {
          var pos = best.length;
          while (pos > 0 && best[pos - 1].sc > sc) pos--;
          best.splice(pos, 0, item);
        }
        if (best.length > limit) best.pop();
      }
    }
    return best;
  }
  function declScore(nameLower, q, oldLower) {
    var ql = q.toLowerCase();
    var terms = ql.split(/\s+/).filter(Boolean);
    var n = nameLower;
    if (n === ql) return 0;
    var allInName = true;
    for (var i = 0; i < terms.length; i++) if (n.indexOf(terms[i]) === -1) { allInName = false; break; }
    if (allInName) {
      if (n.indexOf(ql.replace(/ /g, '_')) === 0) return 1;
      if (n.indexOf(terms[0]) === 0) return 2;
      if (n.indexOf(ql) !== -1) return 3;
      return 4;
    }
    if (oldLower && oldLower.indexOf(ql) !== -1) return 5;
    return 6;
  }
  function modScore(r, q) {
    var ql = q.toLowerCase();
    var n = r.n.toLowerCase();
    if (n === ql || r.o.toLowerCase() === ql) return 0;
    if (r.n.toLowerCase().indexOf(ql) === 0 || r.o.toLowerCase().indexOf(ql) === 0) return 1;
    if (n.indexOf(ql) !== -1) return 2;
    if ((r.pd || '').toLowerCase().indexOf(ql) !== -1) return 3;
    return 5;
  }
  function renderDropdown(q) {
    if (!searchDropdown) return;
    if (!q || q.length < 2) { searchDropdown.hidden = true; searchDropdown.innerHTML = ''; return; }
    searchDropdown.hidden = false;
    if (!NAMES || !MODS) {
      searchDropdown.innerHTML = '<div class="sd-loading">Loading search index…</div>';
      return;
    }
    var dHits = topMatches(NAMES, q, 8, declScore);
    var ql = q.toLowerCase();
    var qterms = ql.split(/\s+/).filter(Boolean);
    var mrows = [];
    for (var mi = 0; mi < MODS.all.length; mi++) {
      var r = MODS.all[mi];
      var ok = true;
      for (var mt = 0; mt < qterms.length; mt++) if (r.h.indexOf(qterms[mt]) === -1) { ok = false; break; }
      if (!ok) continue;
      if (mrows.length < 4 || modScore(r, q) < modScore(mrows[mrows.length - 1], q)) {
        mrows.push(r);
        mrows.sort(function (a, b) { return modScore(a, q) - modScore(b, q) || a.n.localeCompare(b.n); });
        if (mrows.length > 4) mrows.pop();
      }
    }
    var html = '';
    if (dHits.length) {
      html += '<div class="sd-section">Declarations</div>';
      dHits.forEach(function (h) {
        var i = h.idx;
        html += '<a class="sd-item" href="' + esc(docUrl(NAMES.p[i], NAMES.pr[i], 'u' + NAMES.u[i])) + '">' +
          '<span class="sd-name">' + esc(NAMES.n[i]) + '</span>' +
          '<span class="sd-meta"><span class="kind-pill kind-' + esc(NAMES.k[i]) + '">' + esc(NAMES.k[i]) + '</span> ' +
          esc(NAMES.p[i]) + ' · <code>' + esc(NAMES.pr[i]) + '</code>' + (NAMES.ns[i] ? ' · ' + esc(NAMES.ns[i]) : '') + '</span></a>';
      });
    }
    if (mrows.length) {
      html += '<div class="sd-section">Modules</div>';
      mrows.forEach(function (r) {
        html += '<a class="sd-item" href="' + esc(docUrl(r.p, r.n, '')) + '">' +
          '<span class="sd-name">' + esc(r.n) + '</span>' +
          '<span class="sd-meta">' + esc(r.p) + ' · old <code>' + esc(r.o) + '</code>' +
          (r.pd ? ' · ' + esc(r.pd) : '') + '</span></a>';
      });
    }
    if (!dHits.length && !mrows.length) {
      html += '<div class="sd-empty">No declaration or module matches “' + esc(q) + '”.</div>';
    }
    html += '<a class="sd-all" href="' + esc(ROOT + 'docs/search.html') + '?q=' + encodeURIComponent(q) + '">Search all declarations, modules and docstrings →</a>';
    searchDropdown.innerHTML = html;
    dropdownSelected = -1;
  }
  function bindHeaderSearch() {
    if (!searchInput || !searchDropdown) return;
    searchInput.addEventListener('input', function () {
      clearTimeout(searchTimer);
      var q = searchInput.value.trim();
      if (!q || q.length < 2) { renderDropdown(q); return; }
      if (!NAMES) {
        if (searchDropdown) { searchDropdown.hidden = false; searchDropdown.innerHTML = '<div class="sd-loading">Loading search index (about 8.7 MB)…</div>'; }
        loadNames().then(function () { if (searchInput.value.trim() === q) renderDropdown(q); }).catch(function (e) {
          searchDropdown.innerHTML = '<div class="sd-empty">' + esc(e.message) + '</div>';
        });
      } else {
        searchTimer = setTimeout(function () { renderDropdown(q); }, 80);
      }
    });
    searchInput.addEventListener('focus', function () {
      if (searchInput.value.trim().length >= 2) {
        if (!NAMES) loadNames().then(function () { renderDropdown(searchInput.value.trim()); });
        else renderDropdown(searchInput.value.trim());
      }
    });
    searchInput.addEventListener('keydown', function (ev) {
      if (ev.key === 'Escape') { searchDropdown.hidden = true; searchInput.blur(); return; }
      var items = Array.prototype.slice.call(searchDropdown.querySelectorAll('.sd-item'));
      if (ev.key === 'ArrowDown' && items.length) {
        ev.preventDefault(); dropdownSelected = Math.min(items.length - 1, dropdownSelected + 1);
      } else if (ev.key === 'ArrowUp' && items.length) {
        ev.preventDefault(); dropdownSelected = Math.max(0, dropdownSelected - 1);
      } else if (ev.key === 'Enter' && dropdownSelected >= 0 && items[dropdownSelected]) {
        ev.preventDefault(); location.href = items[dropdownSelected].getAttribute('href'); return;
      }
      items.forEach(function (el, i) { el.classList.toggle('active', i === dropdownSelected); });
      if (dropdownSelected >= 0 && items[dropdownSelected]) items[dropdownSelected].scrollIntoView({ block: 'nearest' });
    });
    document.addEventListener('click', function (ev) {
      if (!ev.target.closest('.docs-searchform')) searchDropdown.hidden = true;
    });
    searchInput.addEventListener('blur', function () {
      setTimeout(function () { if (!searchDropdown.matches(':hover')) searchDropdown.hidden = true; }, 180);
    });
  }

  // ---------------------------------------------------------------- page enhancements
  function highlightSignatures() {
    if (!window.LeanHL) return;
    var els = document.querySelectorAll('pre.lean-code[data-lean]');
    for (var i = 0; i < els.length; i++) {
      var el = els[i];
      if (el.getAttribute('data-highlighted')) continue;
      el.innerHTML = window.LeanHL.highlightText(el.textContent, {});
      el.setAttribute('data-highlighted', '1');
    }
  }
  function initProjectTableFilter() {
    var inp = document.getElementById('projTableFilter');
    if (!inp) return;
    var table = document.querySelector('.project-table table');
    if (!table) return;
    var rows = Array.prototype.slice.call(table.querySelectorAll('tbody tr'));
    var count = document.getElementById('projTableCount');
    function apply() {
      var q = inp.value.trim().toLowerCase();
      var terms = q.split(/\s+/).filter(Boolean);
      var shown = 0;
      for (var i = 0; i < rows.length; i++) {
        var hay = rows[i].getAttribute('data-hay') || '';
        var ok = true;
        for (var t = 0; t < terms.length; t++) if (hay.indexOf(terms[t]) === -1) { ok = false; break; }
        rows[i].style.display = ok ? '' : 'none';
        if (ok) shown++;
      }
      if (count) count.textContent = shown.toLocaleString() + ' of ' + rows.length.toLocaleString() + ' modules';
    }
    var timer = null;
    inp.addEventListener('input', function () { clearTimeout(timer); timer = setTimeout(apply, 100); });
    if (count) count.textContent = rows.length.toLocaleString() + ' modules';
  }
  function initTocSpy() {
    var links = Array.prototype.slice.call(document.querySelectorAll('.docs-toc a[data-anchor]'));
    if (!links.length || !('IntersectionObserver' in window)) return;
    var map = {};
    links.forEach(function (a) { map[a.getAttribute('data-anchor')] = a; });
    var current = null;
    var obs = new IntersectionObserver(function (entries) {
      for (var i = 0; i < entries.length; i++) {
        if (entries[i].isIntersecting) {
          var id = entries[i].target.id;
          if (map[id] && current !== map[id]) {
            if (current) current.classList.remove('active');
            current = map[id]; current.classList.add('active');
          }
        }
      }
    }, { rootMargin: '-80px 0px -70% 0px', threshold: 0 });
    document.querySelectorAll('.decl[id]').forEach(function (s) { obs.observe(s); });
  }
  function initKeyboard() {
    document.addEventListener('keydown', function (ev) {
      if (ev.key === '/' && !/INPUT|TEXTAREA|SELECT/.test(document.activeElement.tagName)) {
        if (searchInput) { ev.preventDefault(); searchInput.focus(); }
      }
    });
  }

  // ---------------------------------------------------------------- init / expose
  window.DocsCommon = {
    ROOT: ROOT,
    ready: null,
    fetchGzText: fetchGzText,
    fetchGzJson: fetchGzJson,
    docUrl: docUrl,
    sourceUrl: sourceUrl,
    loadNames: loadNames,
    loadProjectDecls: loadProjectDecls,
    binSearchUid: binSearchUid,
    getNames: function () { return NAMES; },
    getModules: function () { return MODS; },
    setActive: setActive,
    setProject: setProject,
    esc: esc
  };

  window.DocsCommon.ready = loadModules().then(function () {
    initSidebar();
    renderSidebar(true);
    return MODS;
  }).catch(function (e) {
    if (countEl) countEl.textContent = 'Could not load module index: ' + e.message;
    if (listEl) listEl.innerHTML = '<div class="ml-empty">Could not load module index: ' + esc(e.message) + '</div>';
    throw e;
  });

  highlightSignatures();
  initProjectTableFilter();
  initTocSpy();
  bindHeaderSearch();
  initKeyboard();
})();
