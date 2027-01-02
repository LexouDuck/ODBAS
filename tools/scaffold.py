#!/usr/bin/env python3
"""Writes a proof file for an algebra, in Lean, Rocq or Agda, with every property it can settle by itself.

	tools/scaffold.py binary/nat/add                    print it, in each language that it has an expression in
	tools/scaffold.py --language rocq binary/nat/add    in one of them
	tools/scaffold.py --write binary/nat/add            create proofs/rocq/binary/nat/add.v, and so on
	tools/scaffold.py --list                            algebras that can be proved about but have no file

It tries a few automatic proofs for "holds", and small counterexamples for "fails". What it cannot settle
is listed in a comment at the end. An existing file is never overwritten: then, only the properties that
it does not have yet are printed.

An algebra needs an expression in the language, in data/algebras.toml, and the properties need a definition
there: proofs/rocq/Binary.v and proofs/agda/Binary.agda have most of those of binary operations.
"""
from __future__ import annotations

import argparse
import itertools
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

from catalogue import ROOT, Catalogue, load, pascal, snake
from check import AGDA_STDLIB

SCRATCH = ROOT / "build" / "scaffold"


class Unable(Exception):
	"""There is nothing to start from."""


class Language:
	"""How to try proofs, and how to write them down. An attempt is (holds, proof)."""
	folder: Path
	extension: str
	comment: tuple[str, str]

	def __init__(self, catalogue: Catalogue, key: str):
		self.key, self.algebra = key, catalogue.algebras[key]
		self.kind, self.structure = self.algebra["kind"], self.algebra["structure"]
		if self.name not in self.algebra:
			raise Unable(f"say in data/algebras.toml which {self.name.capitalize()} expression it is")
		if catalogue.lean_parameters(key):
			raise Unable("an algebra with parameters needs a human; see proofs/lean/Odbas/Generic.lean")
		self.expression = self.algebra[self.name]
		entry = catalogue.structures[self.structure]
		self.title = f"({entry['symbol']}, {', '.join(catalogue.operations[o]['symbol'] for o in self.algebra['operations'])})"
		self.imports = entry.get("lean_imports", [])

	@property
	def name(self) -> str:
		return type(self).__name__.lower()

	@classmethod
	def file_of(cls, key: str) -> Path:
		return cls.folder / (snake(key) + cls.extension)

	def theorem(self, prop: str) -> str:
		"""What the proof of a property is called."""
		return snake(prop)

	def defined(self) -> set[str]:
		"""The properties that have a definition: Commutative, and so on."""
		raise NotImplementedError

	def done(self, text: str) -> set[str]:
		"""The names of the proofs in a file."""
		raise NotImplementedError

	def settle(self, properties: list[str]) -> dict[str, tuple[bool, str]]:
		"""The first attempt that the prover accepts, for each property that has one."""
		raise NotImplementedError

	def write(self, settled: dict[str, tuple[bool, str]], alone: bool) -> tuple[str, str]:
		"""The start of a file and its proofs, then its end. Without `alone`, just the proofs."""
		raise NotImplementedError


# ------------------------------------------------------------------ Lean

class Lean(Language):
	folder = ROOT / "proofs" / "lean" / "Proofs"
	extension = ".lean"
	comment = "-- ", ""

	SAMPLES = {"Nat": ["0", "1", "2"], "Int": ["0", "1", "2", "(-1)"]}
	HOLDS = ["by decide", "by intros; grind", "by intros; omega",
		"by simp +arith", "fun _ _ => ⟨_, rfl⟩", "fun _ => ⟨_, rfl⟩"]
	FAILS = ["by decide", "by grind"]
	# for structures that come from Mathlib
	SAMPLES_MATHLIB = ["0", "1", "2"]
	HOLDS_MATHLIB = ["by (repeat intro); beta_reduce; ring", "by (repeat intro); simp", "fun _ _ => ⟨_, rfl⟩", "fun _ => ⟨_, rfl⟩"]

	def __init__(self, catalogue: Catalogue, key: str):
		super().__init__(catalogue, key)
		if self.imports:
			self.imports = [*self.imports, "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Ring"]
		# Mathlib has a Group and an Idempotent of its own, so its files say Binary.Group
		self.head = [*(f"import {m}" for m in self.imports), "import Odbas"]
		self.opened = "open Odbas" + ("" if self.imports else f" Odbas.{pascal(self.kind)}")

	def defined(self) -> set[str]:
		sources = (ROOT / "proofs" / "lean" / "Odbas").glob("*.lean")
		return {name for file in sources for name in re.findall(r"^abbrev (\w+)", file.read_text(encoding="utf-8"), re.M)}

	def done(self, text: str) -> set[str]:
		return set(re.findall(r"^theorem (\w+)", text, re.M))

	def statement(self, prop: str, holds: bool) -> str:
		"""Core Lean has a WellFounded and an Empty of its own."""
		name = pascal(prop)
		if self.imports or name in ("WellFounded", "Empty"):
			name = f"{pascal(self.kind)}.{name}"
		return f"{'' if holds else '¬ '}{name} {self.expression}"

	def attempts(self) -> list[tuple[bool, str]]:
		if self.imports:
			return [(True, t) for t in self.HOLDS_MATHLIB] + [
				(False, f"fun h => absurd (h {' '.join(values)}) (by norm_num)")
				for count in (1, 2, 3) for values in itertools.product(self.SAMPLES_MATHLIB, repeat=count)]
		result = [(True, t) for t in self.HOLDS] + [(False, t) for t in self.FAILS]
		for type_name, samples in self.SAMPLES.items():
			if type_name in self.expression:
				for count in (1, 2, 3, 4):
					for values in itertools.product(samples[: 3 if count < 4 else 2], repeat=count):
						result.append((False, f"fun h => absurd (h {' '.join(values)}) (by decide)"))
		return result

	def settle(self, properties: list[str]) -> dict[str, tuple[bool, str]]:
		"""Every attempt is an anonymous example. Lean goes on after an error."""
		lines = [*self.head, self.opened, "set_option maxRecDepth 2000"]
		index: dict[int, tuple[str, bool, str]] = {}
		for prop in properties:
			for holds, proof in self.attempts():
				lines.append(f"example : {self.statement(prop, holds)} := {proof}")
				index[len(lines)] = (prop, holds, proof)
		scratch = SCRATCH / "Scaffold.lean"
		scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")
		log = run(["lake", "env", "lean", "-DmaxErrors=0", str(scratch)], ROOT / "proofs" / "lean")
		failed = {int(n) for n in re.findall(r"Scaffold\.lean:(\d+):\d+: error", log)}
		if not failed and "error" in log:
			sys.exit(log)
		return first(index[line] for line in index if line not in failed)

	def write(self, settled: dict[str, tuple[bool, str]], alone: bool) -> tuple[str, str]:
		namespace = snake(self.key).replace("/", ".")
		text = "\n".join(self.head) + f"\n\n/-! {self.title} -/\n\nnamespace {namespace}\n{self.opened}\n\n" if alone else ""
		for prop, (holds, proof) in settled.items():
			head = f"theorem {snake(prop)} : {self.statement(prop, holds)} :="
			text += f"{head} {proof}\n" if len(head + proof) < 98 else f"{head}\n  {proof}\n"
		return text, f"\nend {namespace}\n" if alone else ""


# ------------------------------------------------------------------ Rocq

class Rocq(Language):
	folder = ROOT / "proofs" / "rocq"
	extension = ".v"
	comment = "(* ", " *)"

	def shared(self) -> list[str]:
		return [pascal(self.kind), *(["Decide"] if self.structure == "bool" else [])]

	def defined(self) -> set[str]:
		file = self.folder / f"{pascal(self.kind)}.v"
		return set(re.findall(r"^Definition (\w+)", file.read_text(encoding="utf-8"), re.M)) if file.exists() else set()

	def done(self, text: str) -> set[str]:
		return set(re.findall(r"^Theorem (\w+)", text, re.M))

	def attempts(self) -> list[tuple[bool, str]]:
		if self.structure == "bool":
			return [(True, "decide_all."), (False, "decide_all.")]
		if self.structure != "nat":
			return [(True, "repeat intro; subst; reflexivity."), (True, "intros a b. eexists. reflexivity.")]
		result = [(True, t) for t in ("repeat intro; lia.", "repeat intro; nia.", "repeat intro; subst; reflexivity.",
			"intros a b. eexists. reflexivity.", "intros a b. destruct a, b; simpl; lia.")]
		for e in ("0", "1"):
			result += [(True, f"exists {e}. intros a. lia."),
				(True, f"exists {e}. split; [intros a; lia |]. intros e H. specialize (H {e}). lia.")]
		for count in (1, 2, 3, 4):
			result += [(False, f"intro H. specialize (H {' '.join(values)}). simpl in H. lia.")
				for values in itertools.product(("0", "1", "2")[: 3 if count < 4 else 2], repeat=count)]
		# there is no such z, no such e, or nothing to undo 0 or 2 with
		result += [(False, "intros [z H]. pose proof (H 0). pose proof (H 1). pose proof (H (S z)). lia."),
			(False, "intros (e & _ & H). specialize (H 0). lia."),
			(False, "intros (e & N & H). specialize (N 1). destruct (H 2) as [b B]. lia."),
			(False, "intros (e & N & H). specialize (N 1). destruct (H 0) as [b B]. lia."),
			(False, "intros (e & N & H). destruct N as [N | N]; specialize (N 1); destruct (H 2) as [b B]; lia."),
			(False, "intros (e & N & H). destruct N as [N | N]; specialize (N 1); destruct (H 0) as [b B]; lia."),
			(False, "intros (e & N & H). specialize (N 1). assert (2 = e) by (apply H; intros; lia). lia."),
			(False, "intro H. destruct (H 1) as [x X]. lia."),
			(False, "intro H. destruct (H 2) as [x X]. nia."),
			(False, "intro H. destruct (H 1) as (x & X & _). lia."),
			(False, "intro H. destruct (H 2) as (x & X & _). nia."),
			(False, "intro H. destruct (H 1 0) as (x & X & _). lia."),
			(False, "intro H. destruct (H 0 1) as (x & X & _). lia.")]
		return result

	def head(self) -> str:
		numbers = "From Coq Require Import Arith Lia.\n" if self.structure == "nat" else ""
		return f"{numbers}From Odbas Require Import {' '.join(self.shared())}.\n"

	def statement(self, prop: str, holds: bool) -> str:
		return f"{'' if holds else '~ '}{pascal(prop)} {self.expression}"

	def settle(self, properties: list[str]) -> dict[str, tuple[bool, str]]:
		for module in self.shared():
			if log := run(["coqc", "-q", "-R", ".", "Odbas", f"{module}.v"], self.folder):
				sys.exit(log)
		lines, index = [self.head()], []
		for prop in properties:
			for holds, proof in self.attempts():
				# a proof is made of sentences, and here it has to be a single tactic
				tactic = re.sub(r"\.\s*$", "", proof).replace(". ", "; ").replace(";;", ";")
				lines.append(f'Goal True. first [assert ({self.statement(prop, holds)}) by (timeout 5 ({tactic})); idtac "ODBAS {len(index)}" | idtac]. Abort.')
				index.append((prop, holds, proof))
		scratch = SCRATCH / "Scaffold.v"
		scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")
		log = run(["coqc", "-q", "-R", ".", "Odbas", str(scratch)], self.folder)
		if "Error" in log:
			sys.exit(log)
		return first(index[int(n)] for n in re.findall(r"^ODBAS (\d+)", log, re.M))

	def write(self, settled: dict[str, tuple[bool, str]], alone: bool) -> tuple[str, str]:
		theorems = [f"Theorem {snake(prop)} : {self.statement(prop, holds)}.\nProof. {proof} Qed.\n" for prop, (holds, proof) in settled.items()]
		return f"{self.head()}\n" * alone + "\n".join(theorems), ""


# ------------------------------------------------------------------ Agda

class Agda(Language):
	folder = ROOT / "proofs" / "agda"
	extension = ".agda"
	comment = "-- ", ""

	# where the type and the operations of a structure are
	TYPES = {"nat": ("ℕ", "Data.Nat"), "bool": ("Bool", "Data.Bool")}
	# where the words of the proofs come from
	WORDS = [("Data.Nat.Tactic.RingSolver", ["solve-∀"]), ("Data.Product", ["_,_", "proj₁", "proj₂"]), ("Decide", ["decide", "refute"]),
		("Relation.Binary.PropositionalEquality", ["refl", "sym", "trans", "cong₂"]), ("Relation.Nullary", ["¬_"]), ("Relation.Nullary.Negation", ["contradiction"])]
	# what the library calls them: +-assoc
	LEMMAS = {"associative": "assoc", "commutative": "comm", "idempotent": "idem"}

	def __init__(self, catalogue: Catalogue, key: str):
		super().__init__(catalogue, key)
		if self.structure not in self.TYPES:
			raise Unable("say in tools/scaffold.py which Agda module its type is in")

	def theorem(self, prop: str) -> str:
		return prop

	def defined(self) -> set[str]:
		file = self.folder / f"{pascal(self.kind)}.agda"
		return set(re.findall(r"^  (\w+) : Set$", file.read_text(encoding="utf-8"), re.M)) if file.exists() else set()

	def done(self, text: str) -> set[str]:
		return set(re.findall(r"^([a-z][\w-]*) : ", text, re.M))

	def definition(self, prop: str) -> str:
		text = (self.folder / f"{pascal(self.kind)}.agda").read_text(encoding="utf-8")
		return re.search(rf"^  {pascal(prop)} = (.*)$", text, re.M)[1]

	def attempts(self, prop: str) -> list[tuple[bool, str]]:
		if self.structure == "bool":
			return [(True, "decide"), (False, "refute")]
		# "∀ a b c → a ∙ b ≡ a ∙ c → b ≡ c" is about three numbers, with one condition
		variables, body = (re.match(r"(?:∀ ([a-z ]+) → )?(.*)$", self.definition(prop))).groups(default="")
		count, conditions = len(variables.split()), 0 if re.search("[Σ(]λ|Σ", body) else body.count("→")
		sign = self.expression.strip("_")
		result = [(True, f"{sign}-{self.LEMMAS[prop]}")] if prop in self.LEMMAS else []
		result += [(True, "λ _ _ → _ , refl"), (True, "λ { _ _ _ _ refl refl → refl }"), (True, f"λ a _ _ → {sign}-cancelˡ-≡ a"), (True, f"λ a b c → {sign}-cancelʳ-≡ b c"),
			(True, f"0 , λ a → {sign}-zeroʳ a , {sign}-zeroˡ a"), (True, f"0 , {sign}-zeroˡ"), (True, f"0 , {sign}-zeroʳ")]
		for e in ("0", "1"):
			result += [(True, f"{e} , (λ a → {sign}-identityʳ a , {sign}-identityˡ a) , λ y h → trans (sym ({sign}-identityʳ y)) (proj₂ (h {e}))"),
				(True, f"{e} , {sign}-identityˡ , λ y h → trans (sym ({sign}-identityʳ y)) (h {e})"),
				(True, f"{e} , {sign}-identityʳ , λ y h → trans (sym ({sign}-identityˡ y)) (h {e})")]
		if count:
			result += [(False, f"λ h → contradiction (h {' '.join([*values, *['refl'] * conditions])}) λ ()")
				for values in itertools.product(("0", "1", "2")[: 3 if count < 4 else 2], repeat=count)]
			if not re.search("[Σ→⊎×λ]", body):
				# it takes as long as some ten counterexamples
				result.insert(1 if count > 2 else len(result), (True, "solve-∀"))
		return result

	def statement(self, prop: str, holds: bool) -> str:
		return f"{'' if holds else '¬ '}{pascal(prop)} {self.expression}"

	def module(self, name: str, proofs: dict[str, tuple[bool, str]]) -> str:
		"""A whole file. It only imports what it uses."""
		type_name, home = self.TYPES[self.structure]
		body = "\n".join(f"{prop} : {self.statement(prop, holds)}\n{prop} = {proof}\n" for prop, (holds, proof) in proofs.items())
		words = set(re.findall(r"[^\s(){}]+", body))
		used = lambda word: word.strip("_") in words
		lemmas = sorted(word for word in words if re.match(rf"{re.escape(self.expression.strip('_'))}-\w", word))
		lines = [f"open import {home} using ({self.expression})"]
		if lemmas:
			lines.append(f"open import {home}.Properties using ({'; '.join(lemmas)})")
		for source, names in self.WORDS:
			if found := [name for name in names if used(name)]:
				lines.append(f"open import {source}{'' if source == 'Decide' else f' using ({chr(59).join(found)})'.replace(';', '; ')}")
		lines.append(f"open import {pascal(self.kind)}")
		return "{-# OPTIONS --safe --without-K #-}\n\n" + f"module {name} where\n\n" + "\n".join(lines) + "\n\n" + body

	def settle(self, properties: list[str]) -> dict[str, tuple[bool, str]]:
		"""Agda stops at the first error, so each attempt has a file of its own. They all go through a single
		process, which keeps the library in its memory. An attempt is not made once another one has worked."""
		library = ROOT / "build" / "agda-stdlib"
		if not library.exists():
			if not Path(AGDA_STDLIB).is_dir():
				sys.exit(f"Agda: no standard library in {AGDA_STDLIB}. Set AGDA_STDLIB to its src folder.")
			shutil.copytree(AGDA_STDLIB, library)
		flags = json.dumps(["--no-libraries", *(f"-i{path}" for path in (SCRATCH, self.folder, library))], ensure_ascii=False)
		process = subprocess.Popen(["agda", "--interaction-json", "--no-libraries"], cwd=SCRATCH, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding="utf-8")
		settled = {}
		for number, prop in enumerate(properties):
			for index, (holds, proof) in enumerate(self.attempts(prop)):
				name = f"Scaffold{number}-{index}"
				file = SCRATCH / f"{name}.agda"
				file.write_text(self.module(name, {prop: (holds, proof)}), encoding="utf-8")
				process.stdin.write(f'IOTCM "{file}" None Direct (Cmd_load "{file}" {flags})\n')
				process.stdin.flush()
				# each one has a single answer: an error, or what is left to do, such as an instance that was not found
				while not (line := process.stdout.readline()).partition("> ")[2].startswith('{"info"') and not line.startswith('{"info"'):
					if not line:
						sys.exit("Agda stopped")
				file.unlink()
				if all(part in line for part in ('"kind":"AllGoalsWarnings"', '"errors":[]', '"visibleGoals":[]', '"invisibleGoals":[]')):
					settled[prop] = holds, proof
					break
		process.stdin.close()
		process.wait()
		return settled

	def write(self, settled: dict[str, tuple[bool, str]], alone: bool) -> tuple[str, str]:
		text = self.module(snake(self.key).replace("/", "."), settled)
		return text if alone else text[text.index(f"open import {pascal(self.kind)}\n\n") + len(f"open import {pascal(self.kind)}\n\n"):], ""


LANGUAGES: dict[str, type[Language]] = {"lean": Lean, "rocq": Rocq, "agda": Agda}


def run(command: list[str], cwd: Path) -> str:
	done = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
	return done.stdout + done.stderr


def first(found) -> dict[str, tuple[bool, str]]:
	settled: dict[str, tuple[bool, str]] = {}
	for prop, holds, proof in found:
		settled.setdefault(prop, (holds, proof))
	return settled


def scaffold(catalogue: Catalogue, language: Language, write: bool) -> None:
	file = language.file_of(language.key)
	done = language.done(file.read_text(encoding="utf-8")) if file.exists() else set()
	defined = language.defined()
	# the ones that are made of others follow from these
	todo = [p.split("/")[1] for p, entry in catalogue.properties.items() if p.startswith(language.kind + "/")
		and "all_of" not in entry and "any_of" not in entry]
	todo = [p for p in todo if pascal(p) in defined and language.theorem(p) not in done]
	if not defined:
		raise Unable(f"no property of this kind has a definition in {language.name.capitalize()} yet")
	settled = language.settle(todo)
	start, end = language.write({p: settled[p] for p in todo if p in settled}, not file.exists())
	missing = [p for p in todo if p not in settled]
	opening, closing = language.comment
	note = f"\n{opening}Not proved here, though the rules may settle it: {', '.join(missing)}{closing}\n" if missing else ""
	if write and not file.exists():
		file.parent.mkdir(parents=True, exist_ok=True)
		file.write_text(start + note + end, encoding="utf-8")
		print(f"{file.relative_to(ROOT)}: {len(settled)} settled, {len(missing)} left")
	else:
		print(start + note + end)


def main() -> None:
	parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
	parser.add_argument("algebra", nargs="*")
	parser.add_argument("--language", choices=LANGUAGES, action="append", help="can be given more than once; without it, all three")
	parser.add_argument("--write", action="store_true")
	parser.add_argument("--list", action="store_true")
	args = parser.parse_args()
	catalogue = load()
	languages = args.language or list(LANGUAGES)
	if args.list:
		for name in languages:
			for key, algebra in catalogue.algebras.items():
				if name in algebra and not LANGUAGES[name].file_of(key).exists():
					print(f"{name:5} {key}")
		return
	SCRATCH.mkdir(parents=True, exist_ok=True)
	for key in args.algebra:
		if key not in catalogue.algebras:
			sys.exit(f"{key}: no such algebra")
		chosen = [name for name in languages if args.language or name in catalogue.algebras[key]]
		if not chosen:
			sys.exit(f"{key}: say in data/algebras.toml which expression it is, in Lean, Rocq or Agda")
		for name in chosen:
			try:
				scaffold(catalogue, LANGUAGES[name](catalogue, key), args.write)
			except Unable as problem:
				print(f"{key}: {problem}", file=sys.stderr)


if __name__ == "__main__":
	main()
