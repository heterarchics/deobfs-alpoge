/* Small dependency-free Lean syntax highlighter with optional readable-name overlay.
 * Exposes window.LeanHL.highlightLine(line, state, leafMap) and highlightText(text, opts).
 * Lean syntax highlighter: it highlights comments, strings, numbers,
 * keywords and identifiers, and optionally overlays unambiguous opaque leaves.
 */
(function () {
  var KW = new Set((
    'theorem lemma def definition structure class inductive instance example abbrev ' +
    'namespace section end open variable variables universe mutual where deriving extends ' +
    'noncomputable private protected public scoped local unsafe partial ' +
    'import module attribute set_option ' +
    'by fun match with have let if then else do return calc obtain rintro intro ' +
    'exact apply rw simp simpa nlinarith linarith omega ring field_simp positivity ' +
    'decide constructor refine cases induction use show from at suffices ' +
    'Type Prop Sort Unit Bool Nat Int Real String List Set Finset true false'
  ).split(/\s+/));

  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }

  function isIdentStart(c) { return /[A-Za-z_]/.test(c); }
  function isIdentPart(c) { return /[A-Za-z0-9_']/.test(c); }

  function hlLine(raw, state, leafMap) {
    var out = '', i = 0, n = raw.length;
    while (i < n) {
      if (state.block > 0) {
        var j = i;
        while (j < n) {
          if (raw[j] === '-' && raw[j + 1] === '/') { state.block--; j += 2; if (state.block === 0) break; }
          else if (raw[j] === '/' && raw[j + 1] === '-') { state.block++; j += 2; }
          else j++;
        }
        out += '<span class="doc">' + esc(raw.slice(i, j)) + '</span>';
        i = j;
        if (state.block > 0) break;
        continue;
      }
      var c = raw[i];
      if (c === '-' && raw[i + 1] === '-') {
        out += '<span class="doc">' + esc(raw.slice(i)) + '</span>';
        break;
      }
      if (c === '/' && raw[i + 1] === '-') {
        var depth = 1, k = i + 2;
        while (k < n && depth > 0) {
          if (raw[k] === '/' && raw[k + 1] === '-') { depth++; k += 2; }
          else if (raw[k] === '-' && raw[k + 1] === '/') { depth--; k += 2; }
          else k++;
        }
        if (depth > 0) {
          state.block = depth;
          out += '<span class="doc">' + esc(raw.slice(i)) + '</span>';
          break;
        }
        out += '<span class="doc">' + esc(raw.slice(i, k)) + '</span>';
        i = k;
        continue;
      }
      if (c === '"') {
        var q = i + 1;
        while (q < n) {
          if (raw[q] === '\\') { q += 2; continue; }
          if (raw[q] === '"') { q++; break; }
          q++;
        }
        out += '<span class="str">' + esc(raw.slice(i, q)) + '</span>';
        i = q;
        continue;
      }
      if (isIdentStart(c)) {
        var p = i + 1;
        while (p < n && isIdentPart(raw[p])) p++;
        // dotted chain (allow projections and qualified names)
        while (raw[p] === '.' && p + 1 < n && isIdentStart(raw[p + 1])) {
          p++;
          while (p < n && isIdentPart(raw[p])) p++;
        }
        var tok = raw.slice(i, p);
        var parts = tok.split('.');
        var changed = [], outParts = [];
        for (var pi = 0; pi < parts.length; pi++) {
          var part = parts[pi];
          var rp = leafMap && Object.prototype.hasOwnProperty.call(leafMap, part) ? leafMap[part] : part;
          if (rp !== part) changed.push(part + ' → ' + rp);
          outParts.push(rp);
        }
        var shown = outParts.join('.');
        if (changed.length) {
          out += '<span class="rn" title="' + esc('readable-name overlay: ' + changed.join('; ')) + '">' + esc(shown) + '</span>';
        } else if (KW.has(shown)) {
          out += '<span class="kw">' + esc(shown) + '</span>';
        } else {
          out += esc(shown);
        }
        i = p;
        continue;
      }
      if (/[0-9]/.test(c)) {
        var d = i + 1;
        while (d < n && /[0-9._]/.test(raw[d])) d++;
        out += '<span class="num">' + esc(raw.slice(i, d)) + '</span>';
        i = d;
        continue;
      }
      out += esc(c);
      i++;
    }
    return out;
  }

  function highlightLine(line, state, leafMap) {
    state = state || { block: 0 };
    return hlLine(String(line == null ? '' : line), state, leafMap || null);
  }

  function highlightText(text, opts) {
    opts = opts || {};
    var state = { block: 0 };
    var lines = String(text == null ? '' : text).split('\n');
    var out = [];
    for (var i = 0; i < lines.length; i++) {
      out.push(hlLine(lines[i], state, opts.leafMap || null));
    }
    return out.join('\n');
  }

  window.LeanHL = { highlightLine: highlightLine, highlightText: highlightText, escape: esc };
})();
