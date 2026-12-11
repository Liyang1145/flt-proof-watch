"""Report source-level gaps in the FLT proof spine without executing upstream code."""
import argparse
import json
from pathlib import Path
import re
import subprocess

UPSTREAM = "https://github.com/ImperialCollegeLondon/FLT"
SPINE = "FLT/Proof.lean"
# The block-comment delimiters are handled with a nesting counter below.
LEX = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"|\r?\n|[^"\n/\-]+|[\s\S]')
DECL = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([\w'.]+)\b")
GAP = re.compile(r"(?<![\w'])\b(?:sorry|admit)\b(?![\w'])")


def source_lines(source):
    """Mask comments and strings while preserving line numbers."""
    out, depth, pos = [], 0, 0
    while pos < len(source):
        if depth:
            if source.startswith("/-", pos):
                depth += 1
                out.append("  ")
                pos += 2
            elif source.startswith("-/", pos):
                depth -= 1
                out.append("  ")
                pos += 2
            else:
                out.append("\n" if source[pos] == "\n" else " ")
                pos += 1
            continue
        token = LEX.match(source, pos).group()
        pos += len(token)
        if token == "/-":
            depth = 1
        if depth or token.startswith(("--", '"')):
            out.append("".join("\n" if x == "\n" else " " for x in token))
        else:
            out.append(token)
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out).splitlines()


def scan(source):
    gaps, declaration = [], None
    for number, line in enumerate(source_lines(source), 1):
        match = DECL.match(line)
        if match:
            declaration = match.group(1)
        if GAP.search(line):
            gaps.append({"line": number, "near_declaration": declaration})
    return gaps


def audit(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
    commit = git("rev-parse", "HEAD")
    # Read the pinned commit, not a mutable working tree or any upstream script.
    source = subprocess.check_output(["git", "-C", str(repo), "show", f"{commit}:{SPINE}"], text=True)
    findings = scan(source)
    for finding in findings:
        finding["source"] = f"{UPSTREAM}/blob/{commit}/{SPINE}#L{finding['line']}"
    return {"upstream": UPSTREAM, "commit": commit, "file": SPINE,
            "method": "source-only literal placeholders; not a Lean proof or an axiom audit",
            "findings": findings}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repo", required=True, type=Path)
    print(json.dumps(audit(cli.parse_args().repo), indent=2))
