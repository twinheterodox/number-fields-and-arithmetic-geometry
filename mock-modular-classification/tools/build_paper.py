"""Build and inspect the reader PDF in a fresh directory, then install it."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
NAME = "mock-modular-classification"
TEX = Path("paper") / f"{NAME}.tex"
PDF = Path("output/pdf") / f"{NAME}.pdf"
TITLE = "Algebraic coefficients of mock modular forms of nonpositive integral weight"
ENV = dict(os.environ, SOURCE_DATE_EPOCH="1797163200", FORCE_SOURCE_DATE="1",
           TZ="UTC", LC_ALL="C")

def run(*argv):
    proc = subprocess.run(argv, env=ENV, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, errors="replace")
    if proc.returncode:
        raise SystemExit(proc.stdout[-3600:])
    return proc.stdout

def main():
    compiler = run("pdflatex", "--version").splitlines()[0]
    with TemporaryDirectory(prefix="mock-modular-classification-") as work:
        for _ in range(3):
            run("pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                "-halt-on-error", "-output-directory=" + work, str(TEX))
        log = (Path(work) / f"{NAME}.log").read_text(errors="replace")
        issues = [s for s in log.splitlines() if
                  ("Warning:" in s and "Shell escape feature is not enabled" not in s)
                  or "Overfull" in s or "Underfull" in s or "Missing character:" in s]
        if issues:
            raise SystemExit("\n".join(issues))
        pdf = Path(work) / PDF.name
        info = dict(re.findall(r"^([A-Za-z]+):\s*(.+)$", run("pdfinfo", str(pdf)), re.M))
        if info.get("Author") != "twinheterodox" or info.get("Title") != TITLE:
            raise SystemExit("Unexpected PDF metadata")
        pages = int(info["Pages"])
        text = run("pdftotext", "-enc", "UTF-8", str(pdf), "-")
        if "??" in text or pages < 1 or "References" not in text:
            raise SystemExit("Check PDF for unresolved references or missing pages")
        (ROOT / PDF).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(pdf, ROOT / PDF)
        report = dict(compiler=compiler, source=str(TEX), pdf=str(PDF),
                      pages=pages, author=info["Author"], title=info["Title"],
                      passes=3, shell_escape=False, status="passed")
        (ROOT / "paper/build-record.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"Built {PDF} ({pages} pages). Metadata and reference checks passed.")

if __name__ == "__main__":
    main()
