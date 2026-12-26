"""Cross-check the article sources without compiling TeX (Python 3.10+).

Use --pdf in an environment with PyMuPDF to inspect the distributed PDFs.
Comparing displays and citation sets does not check translated prose.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ENVIRONMENTS = r"(theorem|lemma|proof|corollary|proposition|figure)"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def inspect_pdf(path, title):
    import pymupdf

    with pymupdf.open(path) as doc:
        check(doc.metadata["author"] == "Runxuan Ma", "Author metadata mismatch")
        fonts = set()
        pages = []
        for page in doc:
            text = page.get_text()
            check(len(text.strip()) > 30, f"Nearly empty page {page.number+1}")
            check("??" not in text and "\ufffd" not in text, f"Unresolved text on p. {page.number+1}")
            check(not page.get_images(), f"Raster image on page {page.number+1}")
            pages.append(text)
            for link in page.get_links():
                if link["kind"] == pymupdf.LINK_GOTO:
                    check(0 <= link["page"] < len(doc), "Invalid local link")
            fonts.update(f[0] for f in page.get_fonts())
        check(all(doc.extract_font(x)[3] for x in fonts), "Missing embedded font")
        joined = "\n".join(pages)
        check(all(word in joined for word in ("paperIII", "Runxuan Ma", "Codex", title)),
              "Missing article identifier, title, author or disclosure")
        print(f"{path.name}: {len(doc)} pages, {len(fonts)} embedded fonts")


def article(stem, pdf):
    src = (ROOT / f"{stem}.tex").read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", src)
    check(len(labels) == len(set(labels)), f"{stem}: duplicate label")
    missing = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", src)) - set(labels)
    check(not missing, f"{stem}: missing labels {sorted(missing)}")
    figures = re.findall(r"\\input\{(figures/[^}]+)\}", src)
    check(len(figures) == len(set(figures)) == 6, f"{stem}: missing or duplicated drawing")
    for f in figures:
        check((ROOT / f).is_file(), f"{stem}: no source for {f}")
    databases = re.findall(r"\\bibliography\{([^}]+)\}", src)
    check(len(databases) == 1, f"{stem}: expected one bibliography")
    bib = []
    for db in databases[0].split(","):
        b = (ROOT / (db+".bib")).read_text(encoding="utf-8")
        bib.extend(re.findall(r"@\w+\{\s*([^,\s]+)\s*,", b))
    check(len(bib) == len(set(bib)), "Repeated bibliography key")
    groups = re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", src)
    cited = Counter(s.strip() for group in groups for s in group.split(","))
    check(not set(cited)-set(bib), f"{stem}: a cited key is absent from the bibliography")
    # Compare source-level mathematical displays. Ignore sentence punctuation,
    # spacing, and prose localized inside a text command.
    blocks = re.findall(r"(?<!\\)\\\[(.*?)\\\]|\\begin\{equation\}(.*?)\\end\{equation\}", src, re.S)
    displays = [re.sub(r"\\text\{[^{}]*\}|\s+", "", a+b).rstrip(",.") for a,b in blocks]
    envs = re.findall(r"\\begin\{"+ENVIRONMENTS+r"\}", src)
    print(f"{stem}: {len(labels)} labels, {len(displays)} displays, "
          f"{len(cited)} references, {len(figures)} vector figures")
    path = ROOT / (stem+".pdf")
    with path.open("rb") as stream:
        check(stream.read(5) == b"%PDF-", f"{path}: missing PDF header")
    if pdf:
        inspect_pdf(path, "正方形内等圆" if stem.endswith("-zh") else "Jammed Equal-Disk")
    return dict(labels=labels, figures=figures, cited=cited, displays=displays, environments=envs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also inspect PDFs with PyMuPDF")
    args = parser.parse_args()
    en, zh = (article(name, args.pdf) for name in ("paperIII", "paperIII-zh"))
    for key in en:
        check(en[key] == zh[key], f"Cross-language mismatch in {key}")


if __name__ == "__main__":
    main()
