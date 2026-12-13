#!/usr/bin/env python3
"""Write docs/overview/index.html and docs/OVERVIEW.md.

    python3 scripts/build_overview.py [--root DIR]

Everything on the page is computed from three files, so that the page cannot drift from the
repository:

    docs/inventory.json   modules, lines, imports between folders, dates, scripts (scripts/inventory.py)
    docs/results.json     the rows of docs/RESULTS.md (scripts/build_results.py)
    docs/themes.json      the themes, their folders, the links between themes, the batches and the
                          ways forward (hand-written; the ways forward quote the documents named)

The page is one self-contained HTML file: inline CSS, inline SVG, a few lines of inline script for
the hover highlight of the dependency graph; no external asset. It follows the reader's light or
dark setting.
"""
import argparse
import html
import json
import os
import re
from collections import Counter, defaultdict
from datetime import date

HERE = os.path.dirname(os.path.abspath(__file__))
GRADES = ["Lean", "Lean, given inputs", "script", "hand"]
GRADE_CLASS = {"Lean": "g-lean", "Lean, given inputs": "g-cond", "script": "g-script", "hand": "g-hand"}
# positions of the themes on the map (centre x, centre y) in a 960 x 610 drawing
POS = {"ladder": (480, 60), "explicit-formulas": (810, 60),
       "eta": (150, 215), "cm-tori": (480, 215), "l-functions": (810, 215),
       "boundary": (150, 400), "siegel": (480, 400), "hodge": (810, 400),
       "galois": (150, 560), "bsd": (480, 560), "quaternion-tunnell": (810, 560)}
BOX_W, BOX_H = 196, 62


def esc(s):
    return html.escape(str(s), quote=True)


def md_inline(s):
    """Backticked spans become <code>; the rest is escaped."""
    parts = re.split(r"(`[^`]*`)", s)
    return "".join(f"<code>{esc(p[1:-1])}</code>" if p.startswith("`") and p.endswith("`") and len(p) > 1
                   else esc(p) for p in parts)


def plain(s):
    return s.replace("`", "")


def batch_link(batch, docs_dir, prefix):
    """Link target for the log of a batch label such as 'S52' or 'S22(c)'."""
    m = re.match(r"S(\d\d)", batch.strip())
    if m:
        for cand in (f"batches/S{m.group(1)}-progress.md", f"S{m.group(1)}-PROGRESS.md"):
            if os.path.exists(os.path.join(docs_dir, cand)):
                return prefix + cand
    return prefix + "PROOF-OUTLINES.md"


def layered(folders, edges):
    """Layers of a dependency graph: a folder sits one layer after the last folder it imports from."""
    deps = defaultdict(set)
    for a, b in edges:
        deps[a].add(b)
    layer = {}

    def depth(f, seen=()):
        if f in layer:
            return layer[f]
        if f in seen:
            return 0
        d = 0
        for g in deps[f]:
            d = max(d, depth(g, seen + (f,)) + 1)
        layer[f] = d
        return d
    for f in folders:
        depth(f)
    return layer, deps


def transitive_reduction(folders, deps):
    reach = {}

    def r(f, seen=()):
        if f in reach:
            return reach[f]
        s = set()
        for g in deps[f]:
            if g in seen:
                continue
            s.add(g)
            s |= r(g, seen + (f,))
        reach[f] = s
        return s
    for f in folders:
        r(f)
    red = []
    for f in folders:
        for g in deps[f]:
            if not any(g in reach[h] for h in deps[f] if h != g):
                red.append((f, g))
    return red


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.dirname(HERE))
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    docs = os.path.join(root, "docs")
    inv = json.load(open(os.path.join(docs, "inventory.json"), encoding="utf-8"))
    res = json.load(open(os.path.join(docs, "results.json"), encoding="utf-8"))
    T = json.load(open(os.path.join(docs, "themes.json"), encoding="utf-8"))
    themes, links = T["themes"], T["links"]
    theme_of = {f: t["id"] for t in themes for f in t["folders"]}
    tindex = {t["id"]: i for i, t in enumerate(themes)}
    mods = [m for m in inv["modules"] if m["package"] == "tau-track" and m["module"] != "TauTrack"]
    by_folder = defaultdict(list)
    for m in mods:
        by_folder[m["folder"]].append(m)
    rows = res["rows"]
    rows_by_folder = defaultdict(list)
    for r in rows:
        rows_by_folder[r["folder"]].append(r)
    tot = Counter(r["grade"] for r in rows)
    scripts = [s for s in inv["scripts"] if "/numerics/" in s["path"] or "/explore/" in s["path"]]
    scripts = [s for s in scripts if s["status"] != "tool"]
    npass = sum(1 for s in scripts if s["status"] == "pass")
    nassert = sum(1 for s in scripts if s["status"] == "pass" and s.get("asserting"))
    ax_line = ""
    axp = os.path.join(docs, "AXIOMS.md")
    if os.path.exists(axp):
        txt = open(axp, encoding="utf-8").read()
        m1 = re.search(r"constants examined[^|]*\|\s*(\d+)", txt)
        m2 = re.search(r"constants depending on an axiom other than[^|]*\|\s*(\d+)", txt)
        if m1 and m2:
            ax_line = (m1.group(1), m2.group(1))
    doc_prefix = "../"          # from docs/overview/ to docs/
    lean_prefix = "../../tau-track/TauTrack/"
    root_prefix = "../../"

    # ---------------------------------------------------------------- totals
    stats = [
        (len(mods), "Lean modules"),
        (f"{sum(m['lines'] for m in mods):,}", "lines of Lean"),
        (f"{sum(m['theorems'] for m in mods):,}", "theorems and lemmas"),
        (len(by_folder), "folders"),
        (len(rows), "results listed"),
        (f"{nassert} + {npass - nassert}", f"of {len(scripts)} scripts pass: asserting + tabulating"),
    ]

    # ---------------------------------------------------------------- theme map (SVG)
    def anchor(p, q):
        """Point on the border of the box centred at p, towards q."""
        (px, py), (qx, qy) = p, q
        dx, dy = qx - px, qy - py
        if dx == 0 and dy == 0:
            return p
        sx = (BOX_W / 2) / abs(dx) if dx else 1e9
        sy = (BOX_H / 2) / abs(dy) if dy else 1e9
        s = min(sx, sy)
        return (px + dx * s, py + dy * s)

    svg = [f'<svg class="map" viewBox="0 0 960 610" role="img" aria-label="The {len(T["themes"])} themes of the library '
           f'and the {len(T["links"])} links between them; each link is listed below the figure.">',
           '<defs><marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" '
           'orient="auto-start-reverse"><path d="M0 0 L10 5 L0 10 z" fill="currentColor"/></marker></defs>']
    for i, l in enumerate(links, 1):
        p, q = POS[l["from"]], POS[l["to"]]
        (x1, y1), (x2, y2) = anchor(p, q), anchor(q, p)
        svg.append(f'<line class="lk" x1="{x1:.0f}" y1="{y1:.0f}" x2="{x2:.0f}" y2="{y2:.0f}" '
                   f'marker-end="url(#arr)"/>')
        t = l.get("at", 0.5)
        mx, my = x1 + (x2 - x1) * t, y1 + (y2 - y1) * t
        svg.append(f'<circle class="lkn" cx="{mx:.0f}" cy="{my:.0f}" r="10"/>'
                   f'<text class="lkt" x="{mx:.0f}" y="{my + 4:.0f}" text-anchor="middle">{i}</text>')
    for t in themes:
        x, y = POS[t["id"]]
        nm = sum(len(by_folder[f]) for f in t["folders"])
        nr = sum(len(rows_by_folder[f]) for f in t["folders"])
        svg.append(f'<a href="#{t["id"]}"><g class="node th{tindex[t["id"]]}">'
                   f'<rect x="{x - BOX_W / 2:.0f}" y="{y - BOX_H / 2:.0f}" width="{BOX_W}" height="{BOX_H}" rx="6"/>'
                   f'<text class="nt" x="{x}" y="{y - 6}" text-anchor="middle">{esc(t["short"])}</text>'
                   f'<text class="ns" x="{x}" y="{y + 14}" text-anchor="middle">{len(t["folders"])} folders · '
                   f'{nm} modules · {nr} results</text></g></a>')
    svg.append("</svg>")
    map_svg = "\n".join(svg)
    title_of = {t["id"]: t["short"] for t in themes}
    link_list = "".join(f'<li><span class="num">{i}</span><b>{esc(title_of[l["from"]])} → '
                        f'{esc(title_of[l["to"]])}.</b> {md_inline(l["label"])}</li>'
                        for i, l in enumerate(links, 1))

    # ---------------------------------------------------------------- themes
    def grade_pills(counter):
        return "".join(f'<span class="pill {GRADE_CLASS[g]}">{counter.get(g, 0)} {esc(g)}</span>'
                       for g in GRADES if counter.get(g, 0))

    theme_html = []
    for t in themes:
        c = Counter(r["grade"] for f in t["folders"] for r in rows_by_folder[f])
        out = [f'<section class="theme th{tindex[t["id"]]}" id="{t["id"]}">',
               f'<h3><span class="swatch"></span>{md_inline(t["title"])}</h3>',
               f'<p class="blurb">{md_inline(t["blurb"])}</p>',
               f'<p class="pills">{grade_pills(c)}</p>']
        for f in t["folders"]:
            ms = by_folder[f]
            fr = rows_by_folder[f]
            fc = Counter(r["grade"] for r in fr)
            subj = ""
            p = os.path.join(docs, "results", f + ".md")
            if os.path.exists(p):
                first = open(p, encoding="utf-8").read().splitlines()[0]
                mm = re.match(r"###\s+`[^`]+`:\s*(.*)", first)
                subj = mm.group(1) if mm else ""
            out.append(f'<details><summary><code>{esc(f)}</code> <span class="subj">{md_inline(subj)}</span>'
                       f'<span class="meta">{len(ms)} modules · {sum(m["lines"] for m in ms):,} lines · '
                       f'{len(fr)} results</span></summary>')
            out.append('<div class="tablewrap"><table><thead><tr><th>Result</th><th>Grade</th><th>File</th>'
                       '<th>Log</th></tr></thead><tbody>')
            for r in fr:
                fl = r["file"]
                if fl.startswith(("scripts/", "docs/")):
                    href = root_prefix + fl
                    if fl.startswith("docs/"):
                        href = doc_prefix + fl[len("docs/"):]
                else:
                    href = lean_prefix + fl
                lean = ", ".join(f"<code>{esc(n.split('.')[-1])}</code>" for n in r["lean"][:3])
                gtext = r["grade_text"] if r["grade"] == "Lean, given inputs" else r["grade"]
                out.append(f'<tr><td>{md_inline(r["result"])}{("<span class=names>" + lean + "</span>") if lean else ""}</td>'
                           f'<td><span class="pill {GRADE_CLASS.get(r["grade"], "")}">{md_inline(gtext)}</span></td>'
                           f'<td><a href="{esc(href)}"><code>{esc(fl.split("/")[-1])}</code></a></td>'
                           f'<td><a href="{esc(batch_link(r["batch"], docs, doc_prefix))}">{esc(r["batch"])}</a></td></tr>')
            out.append("</tbody></table></div></details>")
        out.append("</section>")
        theme_html.append("\n".join(out))

    # ---------------------------------------------------------------- dependency graph of folders
    folders = sorted(by_folder)
    edges = [(e["from"], e["to"]) for e in inv["folder_graph"] if e["from"] in by_folder and e["to"] in by_folder]
    layer, deps = layered(folders, edges)
    red = transitive_reduction(folders, deps)
    nlayers = max(layer.values()) + 1
    cols = defaultdict(list)
    for f in folders:
        cols[layer[f]].append(f)
    # order inside a layer: by theme, then by the mean position of what it imports
    ypos = {}
    for L in range(nlayers):
        def key(f):
            ys = [ypos[g] for g in deps[f] if g in ypos]
            return (sum(ys) / len(ys) if ys else tindex[theme_of.get(f, themes[0]["id"])] * 60, f)
        cols[L].sort(key=key)
        n = len(cols[L])
        for k, f in enumerate(cols[L]):
            ypos[f] = k
    # layers are rows: a folder sits below every folder it imports from
    NW, NH, GX, GY = 126, 24, 8, 46
    widest = max(len(v) for v in cols.values())
    W = widest * (NW + GX) + 12
    H = nlayers * (NH + GY) - GY + 16
    xy = {}
    for L in range(nlayers):
        n = len(cols[L])
        off = (W - n * (NW + GX) + GX) / 2
        for k, f in enumerate(cols[L]):
            xy[f] = (off + k * (NW + GX), 8 + L * (NH + GY))
    g = [f'<svg class="deps" viewBox="0 0 {W} {H}" role="img" aria-label="Which folders of the '
         f'library import which: {len(folders)} folders in {nlayers} rows, {len(red)} arrows.">']
    for (a_, b_) in red:
        (x1, y1), (x2, y2) = xy[a_], xy[b_]
        sx, sy, ex, ey = x1 + NW / 2, y1, x2 + NW / 2, y2 + NH
        my = (sy + ey) / 2
        g.append(f'<path class="dep" data-a="{esc(a_)}" data-b="{esc(b_)}" '
                 f'd="M{sx:.0f} {sy:.0f} C{sx:.0f} {my:.0f} {ex:.0f} {my:.0f} {ex:.0f} {ey:.0f}"/>')
    for f in folders:
        x, y = xy[f]
        fit = f' textLength="{NW - 30}" lengthAdjust="spacingAndGlyphs"' if len(f) > 17 else ""
        g.append(f'<g class="fn th{tindex[theme_of.get(f, themes[0]["id"])]}" data-f="{esc(f)}">'
                 f'<rect x="{x:.0f}" y="{y}" width="{NW}" height="{NH}" rx="4"/>'
                 f'<text x="{x + 6:.0f}" y="{y + 16}"{fit}>{esc(f)}</text>'
                 f'<text class="cnt" x="{x + NW - 5:.0f}" y="{y + 16}" text-anchor="end">{len(by_folder[f])}</text></g>')
    g.append("</svg>")
    deps_svg = "\n".join(g)

    # ---------------------------------------------------------------- timeline
    def d(s):
        y, m, dd = map(int, s.split("-"))
        return date(y, m, dd)
    batches = {b["id"]: b for b in T.get("batches", [])}
    groups = defaultdict(list)
    for m in mods:
        if not m.get("added"):
            continue
        groups[m.get("batch_folder") or ("folder:" + m["folder"])].append(d(m["added"]))
    items = []
    for k, ds in groups.items():
        if k.startswith("folder:"):
            items.append((min(ds), max(ds), k[7:], f"folder {k[7:]}", len(ds), False))
        else:
            items.append((min(ds), max(ds), k, batches.get(k, {}).get("title", ""), len(ds), True))
    items.sort(key=lambda x: (x[0], x[2]))
    if items:
        d0, d1 = min(i[0] for i in items), max(i[1] for i in items)
        span = max(1, (d1 - d0).days)
        LW, RW, RH = 330, 600, 20
        TH = len(items) * RH + 46
        tl = [f'<svg class="tl" viewBox="0 0 {LW + RW + 60} {TH}" role="img" aria-label="When the files of each '
              f'folder and batch were first committed, from {d0.isoformat()} to {d1.isoformat()}.">']
        k = 0
        while True:
            dd = date.fromordinal(d0.toordinal() + k)
            if dd > d1:
                break
            if k % 2 == 0 or span <= 16:
                x = LW + RW * k / span
                tl.append(f'<line class="grid" x1="{x:.0f}" y1="22" x2="{x:.0f}" y2="{TH - 14}"/>'
                          f'<text class="ax" x="{x:.0f}" y="14" text-anchor="middle">{dd.day} {dd.strftime("%b")}</text>')
            k += 1
        for j, (a0, a1, key, title, n, isb) in enumerate(items):
            y = 30 + j * RH
            x0 = LW + RW * (a0 - d0).days / span
            x1 = LW + RW * (a1 - d0).days / span
            label = f"{key}: {plain(title)}" if isb and title else key
            if len(label) > 52:
                label = label[:51] + "…"
            tl.append(f'<text class="lab{" bt" if isb else ""}" x="{LW - 10}" y="{y + 10}" text-anchor="end">{esc(label)}</text>')
            tl.append(f'<rect class="bar{" bb" if isb else ""}" x="{x0 - 4:.0f}" y="{y}" width="{max(8, x1 - x0 + 8):.0f}" height="12" rx="3"/>')
            tl.append(f'<text class="cnt" x="{max(x1, x0) + 10:.0f}" y="{y + 10}">{n}</text>')
        tl.append("</svg>")
        tl_svg = "\n".join(tl)
    else:
        tl_svg = "<p>No dates recorded.</p>"

    # ---------------------------------------------------------------- ways forward
    fw = []
    for it in T.get("forward", []):
        inl = "".join(f"<li>{md_inline(x)}</li>" for x in it.get("in_lean", []))
        notl = "".join(f"<li>{md_inline(x)}</li>" for x in it.get("not_done", []))
        src = it.get("source", "")
        fw.append(f'<article class="fw{" bridge" if it.get("bridge") else ""}"><h4>{md_inline(it["title"])}</h4>'
                  f'<p>{md_inline(it["text"])}</p>'
                  + (f'<div class="cols"><div><h5>In Lean</h5><ul>{inl}</ul></div>' if inl else '<div class="cols">')
                  + (f'<div><h5>Not done</h5><ul>{notl}</ul></div>' if notl else "") + "</div>"
                  + (f'<p class="src">As recorded in {md_inline(src)}.</p>' if src else "") + "</article>")
    bridges = [x for x, it in zip(fw, T.get("forward", [])) if it.get("bridge")]
    others = [x for x, it in zip(fw, T.get("forward", [])) if not it.get("bridge")]

    css = CSS
    page = f"""<title>Tau-Track Overview</title>
<style>{css}</style>
<div class="wrap">
<header>
<p class="eyebrow">morley-smith-formal · tau-track</p>
<h1>How the library fits together</h1>
<p class="lede">A Lean 4 library on Mathlib and TauCeti, written in batches between October and December 2026.
This page shows its themes and the links between them, every result with its grade, which folders depend on which,
when each part was written, and the directions recorded as open. All numbers are computed from the repository.</p>
<nav><a href="#map">Map</a><a href="#themes">Themes and results</a><a href="#deps">Folder dependencies</a>
<a href="#timeline">Timeline</a><a href="#forward">Ways forward</a></nav>
</header>

<section class="stats">{"".join(f'<div><b>{esc(v)}</b><span>{esc(k)}</span></div>' for v, k in stats)}</section>
<p class="grades">Each result has one grade:
<span class="pill g-lean">{tot.get("Lean", 0)} Lean</span> proved in Lean on the three standard axioms;
<span class="pill g-cond">{tot.get("Lean, given inputs", 0)} Lean, given inputs</span> proved in Lean from a named hypothesis that stands for a theorem not formalised here (<a href="{doc_prefix}INPUTS.md">INPUTS.md</a>);
<span class="pill g-script">{tot.get("script", 0)} script</span> checked by an exact or high-precision computation;
<span class="pill g-hand">{tot.get("hand", 0)} hand</span> an argument written out in a document.
{f'Axioms: {ax_line[0]} constants examined, {ax_line[1]} depend on an axiom other than <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code> (<a href="{doc_prefix}AXIOMS.md">AXIOMS.md</a>).' if ax_line else ''}</p>

<section id="map">
<h2>The themes and how they connect</h2>
<figure>{map_svg}
<figcaption>{len(T["themes"])} themes. An arrow from A to B means that B uses or rereads something established in A; the
numbers refer to the list below. Each box links to its theme.</figcaption></figure>
<ol class="links">{link_list}</ol>
</section>

<section id="themes">
<h2>Themes and results</h2>
<p>Open a folder to see its results: the statement, its grade, the file, and the log of the batch that
produced it. The same rows, with full Lean names, are in <a href="{doc_prefix}RESULTS.md">RESULTS.md</a>.</p>
{"".join(theme_html)}
</section>

<section id="deps">
<h2>Which folder imports which</h2>
<figure><div class="scroll">{deps_svg}</div>
<figcaption>Generated from the <code>import</code> lines. A folder sits below every folder it imports from: a
line from a box up to another means that a file of the lower folder imports a file of the upper one. Lines
implied by a chain of others are left out. The number in a box is its count of modules; the colour is its
theme. Point at a folder, or click it, to see its lines.</figcaption></figure>
</section>

<section id="timeline">
<h2>When each part was written</h2>
<figure><div class="scroll">{tl_svg}</div>
<figcaption>First commit dates of the Lean files. Rows with a batch number are the batches S41 to S72, whose
files were regrouped by subject (<a href="{doc_prefix}NAMING-MAP.md">NAMING-MAP.md</a>); the other rows are the
folders written before them. The number is the count of files. The logs are in
<a href="{doc_prefix}batches/README.md">batches/</a>.</figcaption></figure>
</section>

<section id="forward">
<h2>Ways forward</h2>
<p>The open items, as the roadmap and the status documents state them, each with what is in Lean now and what is not done.</p>
<h3>Five bridges between the parts</h3>
<div class="fwgrid">{"".join(bridges)}</div>
<h3>Open items by theme</h3>
<div class="fwgrid">{"".join(others)}</div>
</section>

<footer><p>Generated by <code>scripts/build_overview.py</code> from <code>docs/inventory.json</code>,
<code>docs/results.json</code> and <code>docs/themes.json</code>. Front page: <a href="{doc_prefix}README.md">docs/README.md</a>.</p></footer>
</div>
<script>
(function () {{
  var svg = document.querySelector('svg.deps'); if (!svg) return;
  var nodes = svg.querySelectorAll('g.fn'), paths = svg.querySelectorAll('path.dep');
  function set(f) {{
    svg.classList.toggle('focus', !!f);
    paths.forEach(function (p) {{ p.classList.toggle('on', !!f && (p.dataset.a === f || p.dataset.b === f)); }});
    nodes.forEach(function (n) {{
      var on = n.dataset.f === f;
      paths.forEach(function (p) {{ if (f && ((p.dataset.a === f && p.dataset.b === n.dataset.f) || (p.dataset.b === f && p.dataset.a === n.dataset.f))) on = true; }});
      n.classList.toggle('on', !!f && on);
    }});
  }}
  nodes.forEach(function (n) {{
    n.addEventListener('mouseenter', function () {{ set(n.dataset.f); }});
    n.addEventListener('mouseleave', function () {{ set(null); }});
    n.addEventListener('click', function () {{ set(svg.dataset.pin === n.dataset.f ? (svg.dataset.pin = '', null) : (svg.dataset.pin = n.dataset.f)); }});
  }});
}})();
</script>
"""
    os.makedirs(os.path.join(docs, "overview"), exist_ok=True)
    with open(os.path.join(docs, "overview", "index.html"), "w", encoding="utf-8") as fh:
        fh.write("<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n"
                 "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"
                 + page.split("<div class=\"wrap\">")[0] + "</head>\n<body>\n<div class=\"wrap\">"
                 + page.split("<div class=\"wrap\">", 1)[1] + "</body>\n</html>\n")
    # the same page without the document skeleton and without links to files, for a viewer that
    # supplies its own skeleton and has only this one file
    solo = re.sub(r'<a href="\.\./[^"]*">(.*?)</a>', r"\1", page, flags=re.S)
    solo = solo.replace("</title>", '</title>\n<meta name="claude:viewport-fit-sides" content="cover">', 1)
    with open(os.path.join(docs, "overview", "page.html"), "w", encoding="utf-8") as fh:
        fh.write(solo)

    # ---------------------------------------------------------------- OVERVIEW.md
    M = ["# Overview\n",
         "Generated by `scripts/build_overview.py` from `docs/inventory.json`, `docs/results.json` and "
         "`docs/themes.json`; do not edit by hand. The same content with diagrams is "
         "[`overview/index.html`](overview/index.html).\n",
         "## Totals\n", "| | |\n|---|---|"]
    M += [f"| {k} | {v} |" for v, k in stats]
    M.append("| results by grade | " + ", ".join(f"{tot.get(g_, 0)} {g_}" for g_ in GRADES) + " |\n")
    M.append("## Themes\n")
    M.append("| theme | folders | modules | results (Lean / given inputs / script / hand) |\n|---|---|---|---|")
    for t in themes:
        c = Counter(r["grade"] for f in t["folders"] for r in rows_by_folder[f])
        M.append(f"| {t['title']} | {', '.join('`' + f + '`' for f in t['folders'])} | "
                 f"{sum(len(by_folder[f]) for f in t['folders'])} | "
                 + " / ".join(str(c.get(g_, 0)) for g_ in GRADES) + " |")
    M.append("")
    for t in themes:
        M.append(f"### {t['title']}\n\n{t['blurb']}\n")
    M.append("## How the themes connect\n")
    for i, l in enumerate(links, 1):
        M.append(f"{i}. **{title_of[l['from']]} → {title_of[l['to']]}.** {l['label']}")
    M.append("\n## Folder dependencies\n")
    M.append("A folder is listed with the folders it imports from directly (arrows implied by others left out).\n")
    for f in folders:
        outs = sorted(b_ for a_, b_ in red if a_ == f)
        M.append(f"- `{f}` ({len(by_folder[f])} modules): " + (", ".join(f"`{x}`" for x in outs) if outs else "no import inside the library"))
    M.append("\n## Ways forward\n")
    M.append("The open items, as the roadmap and the status documents state them, each with what is in Lean now and what is not done.\n")
    for it in T.get("forward", []):
        M.append(f"### {it['title']}\n\n{it['text']}\n")
        if it.get("in_lean"):
            M.append("In Lean:\n" + "\n".join(f"- {x}" for x in it["in_lean"]) + "\n")
        if it.get("not_done"):
            M.append("Not done:\n" + "\n".join(f"- {x}" for x in it["not_done"]) + "\n")
        if it.get("source"):
            M.append(f"As recorded in {it['source']}.\n")
    with open(os.path.join(docs, "OVERVIEW.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(M))
    print(f"overview: {len(themes)} themes, {len(links)} links, {len(folders)} folders in {nlayers} layers, "
          f"{len(red)} arrows drawn of {len(edges)}, {len(items)} timeline rows, {len(T.get('forward', []))} ways forward")


CSS = """
/* layout: one column of text at reading width; figures may run wider and scroll on their own */
:root{
  --bg:#f6f7f9; --panel:#ffffff; --ink:#14202b; --muted:#566575; --rule:#d5dbe2; --accent:#0b5f73;
  --c0:#2a6fb0; --c1:#b3541e; --c2:#2e7d4f; --c3:#8a5a00; --c4:#7a4fa3; --c5:#b23a55; --c6:#0e7c86; --c7:#5d6b1e;
  --c8:#4e5d94; --c9:#9e4770; --c10:#1f6f5b;
  --lean:#1f7a4d; --cond:#8a5a00; --script:#2a6fb0; --hand:#7a4fa3;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
  --sans:system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;
  --mono:ui-monospace,"SF Mono",Menlo,Consolas,"DejaVu Sans Mono",monospace;
}
@media (prefers-color-scheme: dark){ :root:not([data-theme="light"]){
  --bg:#10161c; --panel:#18212a; --ink:#e6ebf0; --muted:#9aa8b6; --rule:#2c3946; --accent:#6cc5d8;
  --c0:#7fb4ea; --c1:#f0a070; --c2:#7fcf9f; --c3:#e0b45a; --c4:#c3a3e6; --c5:#f08fa5; --c6:#6fd0d8; --c7:#b9c86a;
  --c8:#9aa9e6; --c9:#e699be; --c10:#72d4ba;
  --lean:#7fcf9f; --cond:#e0b45a; --script:#7fb4ea; --hand:#c3a3e6; color-scheme:dark } }
:root[data-theme="dark"]{
  --bg:#10161c; --panel:#18212a; --ink:#e6ebf0; --muted:#9aa8b6; --rule:#2c3946; --accent:#6cc5d8;
  --c0:#7fb4ea; --c1:#f0a070; --c2:#7fcf9f; --c3:#e0b45a; --c4:#c3a3e6; --c5:#f08fa5; --c6:#6fd0d8; --c7:#b9c86a;
  --c8:#9aa9e6; --c9:#e699be; --c10:#72d4ba;
  --lean:#7fcf9f; --cond:#e0b45a; --script:#7fb4ea; --hand:#c3a3e6; color-scheme:dark }
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.55 var(--sans)}
.wrap{max-width:1080px;margin:0 auto;padding-block:28px 60px;
  padding-left:max(16px,env(safe-area-inset-left,0px));padding-right:max(16px,env(safe-area-inset-right,0px))}
h1,h2,h3,h4{font-family:var(--serif);font-weight:600;line-height:1.2;text-wrap:balance;margin:0}
h1{font-size:clamp(1.8rem,4.2vw,2.7rem);margin-top:.2em}
h2{font-size:1.55rem;margin:2.4em 0 .5em;padding-top:.7em;border-top:1px solid var(--rule)}
h3{font-size:1.2rem;margin:1.4em 0 .4em}
h4{font-size:1.02rem;margin:0 0 .3em}
h5{font:600 .72rem/1.2 var(--sans);letter-spacing:.07em;text-transform:uppercase;color:var(--muted);margin:.6em 0 .2em}
p{margin:.5em 0;max-width:70ch} a{color:var(--accent)} a:focus-visible,summary:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
code{font:0.88em var(--mono);overflow-wrap:anywhere}
.eyebrow{font:600 .75rem var(--sans);letter-spacing:.09em;text-transform:uppercase;color:var(--muted);margin:0}
.lede{font-size:1.06rem;color:var(--muted)}
nav{display:flex;flex-wrap:wrap;gap:6px 18px;margin-top:14px;font-size:.95rem}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(140px,1fr));gap:1px;background:var(--rule);
  border:1px solid var(--rule);border-radius:8px;overflow:hidden;margin:26px 0 12px}
.stats div{background:var(--panel);padding:12px 14px;display:flex;flex-direction:column}
.stats b{font:600 1.45rem var(--serif);font-variant-numeric:tabular-nums}
.stats span{font-size:.82rem;color:var(--muted)}
.grades{max-width:none;font-size:.93rem;color:var(--muted)}
.pill{display:inline-block;font:600 .74rem/1.5 var(--sans);padding:0 8px;border-radius:999px;border:1px solid currentColor;
  white-space:nowrap;margin-right:4px}
td .pill{white-space:normal;border-radius:8px}
.g-lean{color:var(--lean)} .g-cond{color:var(--cond)} .g-script{color:var(--script)} .g-hand{color:var(--hand)}
figure{margin:14px 0} figcaption{font-size:.88rem;color:var(--muted);max-width:80ch;margin-top:6px}
.scroll,.tablewrap{overflow-x:auto}
svg{display:block;max-width:100%;height:auto} svg.deps{min-width:860px}
svg text{font-family:var(--sans);fill:var(--ink)}
.map .lk{stroke:var(--muted);stroke-width:1.3;color:var(--muted)}
.map .lkn{fill:var(--bg);stroke:var(--muted);stroke-width:1}
.map .lkt{font-size:11px;font-weight:600}
.map .node rect{fill:var(--panel);stroke-width:2}
.map .nt{font-size:15px;font-weight:600;font-family:var(--serif)} .map .ns{font-size:10.5px;fill:var(--muted)}
.map a{text-decoration:none}
.th0 rect,.th0 .swatch{stroke:var(--c0)} .th1 rect{stroke:var(--c1)} .th2 rect{stroke:var(--c2)} .th3 rect{stroke:var(--c3)}
.th4 rect{stroke:var(--c4)} .th5 rect{stroke:var(--c5)} .th6 rect{stroke:var(--c6)} .th7 rect{stroke:var(--c7)}
.th8 rect{stroke:var(--c8)} .th9 rect{stroke:var(--c9)} .th10 rect{stroke:var(--c10)}
.th0 .swatch{background:var(--c0)} .th1 .swatch{background:var(--c1)} .th2 .swatch{background:var(--c2)} .th3 .swatch{background:var(--c3)}
.th4 .swatch{background:var(--c4)} .th5 .swatch{background:var(--c5)} .th6 .swatch{background:var(--c6)} .th7 .swatch{background:var(--c7)}
.th8 .swatch{background:var(--c8)} .th9 .swatch{background:var(--c9)} .th10 .swatch{background:var(--c10)}
.swatch{display:inline-block;width:.7em;height:.7em;border-radius:2px;margin-right:.5em}
ol.links{list-style:none;padding:0;margin:10px 0;display:grid;grid-template-columns:repeat(auto-fit,minmax(300px,1fr));gap:6px 28px;font-size:.93rem}
ol.links li{padding-left:30px;position:relative}
.num{position:absolute;left:0;top:.15em;width:21px;height:21px;border:1px solid var(--muted);border-radius:50%;
  font:600 .72rem/19px var(--sans);text-align:center}
.theme{margin:22px 0}
.blurb{color:var(--muted)}
details{border-top:1px solid var(--rule)} details:last-of-type{border-bottom:1px solid var(--rule)}
summary{cursor:pointer;padding:8px 2px;display:flex;flex-wrap:wrap;gap:4px 12px;align-items:baseline}
summary code{font-weight:600;font-size:.95rem}
.subj{flex:1 1 260px;min-width:0;font-size:.93rem} .meta{font-size:.8rem;color:var(--muted);font-variant-numeric:tabular-nums}
table{border-collapse:collapse;width:100%;font-size:.9rem;margin:2px 0 14px}
th{font:600 .72rem var(--sans);letter-spacing:.06em;text-transform:uppercase;color:var(--muted);text-align:left;padding:6px 10px 6px 0}
td{vertical-align:top;padding:7px 10px 7px 0;border-top:1px solid var(--rule)}
td:first-child{min-width:260px} td:nth-child(3) code,td:nth-child(4){white-space:nowrap;overflow-wrap:normal}
.names{display:block;color:var(--muted);font-size:.86em;margin-top:2px}
.deps .dep{fill:none;stroke:var(--muted);stroke-width:1;opacity:.45}
.deps .fn rect{fill:var(--panel);stroke-width:1.5} .deps .fn text{font-size:11px} .deps .fn .cnt{fill:var(--muted);font-size:10px}
.deps .fn{cursor:pointer}
.deps.focus .dep{opacity:.08} .deps.focus .dep.on{opacity:1;stroke:var(--accent);stroke-width:1.8}
.deps.focus .fn{opacity:.35} .deps.focus .fn.on{opacity:1}
.tl .grid{stroke:var(--rule);stroke-width:1} .tl .ax{font-size:10px;fill:var(--muted)}
.tl .lab{font-size:11.5px} .tl .lab.bt{font-weight:600} .tl .cnt{font-size:10px;fill:var(--muted)}
.tl .bar{fill:var(--muted);opacity:.55} .tl .bar.bb{fill:var(--accent);opacity:1}
.fwgrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,420px),1fr));gap:16px}
.fw{background:var(--panel);border:1px solid var(--rule);border-radius:8px;padding:14px 16px;min-width:0}
.fw p{font-size:.94rem} .fw ul{margin:.2em 0;padding-left:1.1em;font-size:.9rem}
.fw .cols{display:grid;grid-template-columns:repeat(auto-fit,minmax(180px,1fr));gap:4px 18px}
.fw .src{font-size:.82rem;color:var(--muted)}
footer{margin-top:40px;font-size:.85rem;color:var(--muted);border-top:1px solid var(--rule);padding-top:12px}
@media (prefers-reduced-motion:no-preference){ .deps .dep,.deps .fn{transition:opacity .15s} }
"""

if __name__ == "__main__":
    main()
