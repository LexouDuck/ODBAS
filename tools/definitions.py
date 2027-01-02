"""What the operations are in each proof language: the text of their definitions, which may be ours, or
in the library of the language. Used by tools/check.py, once it knows where to look."""

from __future__ import annotations

import json
import re
import subprocess
from functools import cache
from pathlib import Path

from catalogue import ROOT

LEAN = ROOT / "proofs" / "lean"

# Mathlib writes some definitions once for two operations, and Lean finds the second one by itself.
TRANSLATED = {"additive": "This, with + for *, − for ⁻¹ and 0 for 1:", "dual": "This, with ≥ for ≤, ⊓ for ⊔ and min for max:"}


def after_brackets(text: str) -> str:
	"""What follows an attribute, "@[…]", which may have comments in it."""
	depth = i = 0
	while i < len(text):
		if text.startswith("/-", i):
			# the comment may go on after the lines that we have
			end = text.find("-/", i)
			if end < 0:
				return ""
			i = end + 2
			continue
		depth += {"[": 1, "]": -1}.get(text[i], 0)
		i += 1
		if text[i - 1] == "]" and depth == 0:
			break
	return text[i:]


def first_words(comment: str) -> str:
	"""The first paragraph, and what it announces."""
	paragraphs = re.split(r"\n\s*\n", comment.partition("```")[0].strip())
	last = 0
	while last + 1 < len(paragraphs) and not paragraphs[last].rstrip().endswith((".", "!", "?", ")", "`")):
		last += 1
	return "\n\n".join(paragraphs[:last + 1]).strip()


def tidy(text: str, fields: list[str] = []) -> str:
	"""A Lean definition without what only matters to Lean: attributes, modifiers, remarks for those who
	work on it. Of an instance with many fields, only `fields` are kept."""
	doc, rest = "", text.strip()
	while True:
		if rest.startswith("/-"):
			comment, _, rest = rest.partition("-/")
			if comment.startswith("/--"):
				doc = doc or first_words(comment[3:])
		elif rest.startswith("@["):
			rest = after_brackets(rest)
		elif rest.startswith("--"):
			rest = rest.partition("\n")[2]
		else:
			break
		rest = rest.strip()
	rest = re.sub(r"^((public|private|protected|noncomputable|nonrec) )+", "", rest)
	rest = re.sub(r"\n\s*/-(?!-).*?-/", "", rest, flags=re.S)
	rest = re.sub(r"/--(.*?)-/", lambda m: f"/-- {first_words(m[1])} -/", rest, flags=re.S)
	rest = re.sub(r"\(@& (\w+)\)|@& ", lambda m: m[1] or "", rest)
	head, where, body = rest.partition(" where\n")
	if where:
		parts = [part for part in re.split(r"^(?=  \S)", body, flags=re.M) if part.strip()]
		kept = [part.rstrip() for part in parts if part.split()[0] in fields]
		if kept and len(kept) < len(parts):
			rest = "\n".join([f"{head} where", *kept, "  -- …"])
	return (f"/-- {doc} -/\n" if doc else "") + rest


def declaration(lines: list[str], first: int, last: int) -> tuple[int, int]:
	"""The lines to show, for something that Lean finds in lines `first` to `last`, from 1. For what is
	made by `deriving` or by `to_additive`, that is not a definition yet, but it is part of one."""
	blank = lambda number: not 1 <= number <= len(lines) or not lines[number - 1].strip()
	text = "\n".join(lines[first - 1:last])
	if text.lstrip().startswith("deriving"):
		while not blank(first - 1):
			first -= 1
	elif not tidy(text):
		while not blank(last + 1):
			last += 1
	return first, last


@cache
def lines_of(path: Path) -> list[str]:
	return path.read_text(encoding="utf-8").split("\n")


class LeanLibraries:
	"""Finds the file of a Lean module, and its page on GitHub."""

	def __init__(self):
		run = lambda *command: subprocess.run(command, cwd=LEAN, capture_output=True, text=True, check=True).stdout.strip()
		version = (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip().rpartition(":")[2]
		self.folders = [(LEAN, "", ""),
			(Path(run("lake", "env", "lean", "--print-prefix")) / "src" / "lean", "Lean", f"https://github.com/leanprover/lean4/blob/{version}/src/")]
		for package in json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
			name = package["name"]
			self.folders.append((LEAN / ".lake" / "packages" / name, name.capitalize(), f"{package['url'].removesuffix('.git')}/blob/{package['rev']}/"))

	@cache
	def find(self, module: str) -> tuple[Path, str, str] | None:
		"""The file, the name of the library, and the address. The last two are only for those of others."""
		for folder, library, address in self.folders:
			path = folder / (module.replace(".", "/") + ".lean")
			if path.exists():
				return path, library, address + path.relative_to(folder).as_posix() if library else path.relative_to(ROOT).as_posix()
		return None

	def definition(self, found: dict) -> dict | None:
		"""`found` is what #odbas_define says: a name, its module, its lines."""
		place = self.find(found["module"])
		if not place or not found["line"]:
			return None
		path, library, address = place
		lines = lines_of(path)
		first, last = declaration(lines, found["line"], found["end_line"])
		source = tidy("\n".join(lines[first - 1:last]), found["fields"])
		if last > found["end_line"]:
			source = f"-- {TRANSLATED['dual' if 'to_dual' in lines[first - 1] else 'additive']}\n{source}"
		return {"name": found["name"], "used": found["used"], "source": source, "library": library, "path": address, "line": first, "end_line": last}


	def theorems(self, proof: dict) -> list[dict]:
		"""Those that a short proof refers to, which says little to a reader who cannot see them. Of a long
		one, only what it states is shown."""
		words = referred(proof["source"])
		named = [found for found in proof["theorems"] if found["name"] in words or found["name"].rpartition(".")[2] in {w.rpartition(".")[2] for w in words}]
		if not words or len(named) > MANY_THEOREMS:
			return []
		shown = [d for d in (self.definition(found | {"fields": [], "used": False}) for found in named) if d]
		return [d | {"source": shortened(d["source"])} for d in shown]


# A proof refers to more theorems than this when it says by itself what it does.
MANY_THEOREMS = 4
SHORT_PROOF, LONG_PROOF = 3, 30


def referred(source: str) -> set[str]:
	"""The names in a proof, without what it proves. None, when the proof is more than a few lines long."""
	_, _, body = re.sub(r"--.*", "", source).partition(" :=")
	# `(n := 2)` in the statement is not where the proof starts
	while re.match(r"[^()]*\)", body) and " :=" in body:
		body = body.partition(" :=")[2]
	lines = [line for line in body.split("\n") if line.strip()]
	return set(re.findall(r"[^\W\d][\w.'!?]*", body)) if len(lines) <= SHORT_PROOF else set()


def shortened(source: str) -> str:
	lines = source.split("\n")
	return source if len(lines) <= LONG_PROOF else "\n".join([*lines[:LONG_PROOF], "  -- …"])


@cache
def of_properties() -> dict[str, tuple[str, str]]:
	"""Every `abbrev` of proofs/lean/Odbas -> its text and its file, by its full name."""
	found = {}
	for path in sorted((ROOT / "proofs" / "lean" / "Odbas").glob("*.lean")):
		text = path.read_text(encoding="utf-8")
		opened: list[str] = []
		pattern = r"^(?:namespace (?P<opens>\S+)|end (?P<ends>\S+)|(?P<source>(?:/--(?:(?!-/).)*-/\n)?abbrev (?P<name>\w+)\b.*?)(?=\n\n|\nabbrev|\n/--|\nend|\Z))"
		for match in re.finditer(pattern, text, re.M | re.S):
			if match["opens"]:
				opened.append(match["opens"])
			elif match["ends"]:
				# or else it is the end of a section
				if opened and opened[-1] == match["ends"]:
					opened.pop()
			else:
				found[".".join([*opened, match["name"]])] = (match["source"], path.relative_to(ROOT).as_posix())
	return found
