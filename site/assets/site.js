(function () {
  var root = document.documentElement;
  var btn = document.getElementById('themeToggle');
  function apply(t) {
    root.dataset.theme = t;
    if (btn) btn.textContent = t === 'dark' ? 'Light mode' : 'Dark mode';
  }
  var saved = null;
  try { saved = localStorage.getItem('portal-theme'); } catch (e) {}
  var initial = saved || 'light';
  apply(initial);
  if (btn) {
    btn.addEventListener('click', function () {
      var next = root.dataset.theme === 'dark' ? 'light' : 'dark';
      apply(next);
      try { localStorage.setItem('portal-theme', next); } catch (e) {}
    });
  }
})();

(function () {
  if (document.getElementById('global-warning')) return;
  var el = document.createElement('div');
  el.id = 'global-warning';
  el.className = 'global-warning';
  el.setAttribute('role', 'alert');
  el.textContent = 'Warning: This project has been built predominantly by an LLM orchestrator. Human expert review of its content is underway. This is a work in progress; please check this site and its GitHub repository for updates.';
  document.body.insertBefore(el, document.body.firstChild);
  function setH() { document.documentElement.style.setProperty('--global-warning-h', el.offsetHeight + 'px'); }
  setH();
  window.addEventListener('resize', setH);
})();
