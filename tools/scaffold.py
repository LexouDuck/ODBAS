#!/usr/bin/env python3
"""Writes a Lean proof file for an algebra, with every property it can settle by itself.

	tools/scaffold.py binary/int/max            print it
	tools/scaffold.py --write binary/int/max    create proofs/lean/Proofs/binary/int/max.lean
	tools/scaffold.py --list                    algebras that can be proved about but have no file

It tries a few automatic tactics for "holds", and small counterexamples for "fails". What it
cannot settle is listed in a comment at the end. An existing file is
never overwritten: with --write, only properties it does not have yet are printed.
"""
from __future__ import annotations

import argparse
import itertools
import re
import subprocess
import sys

from catalogue import KINDS, ROOT, load, pascal, snake

LEAN = ROOT / "proofs" / "lean"

SAMPLES = {"Nat": ["0", "1", "2"], "Int": ["0", "1", "2", "(-1)"]}
HOLDS = ["by decide", "by intros; grind", "by intros; omega",
	"by simp +arith", "fun _ _ => ⟨_, rfl⟩", "fun _ => ⟨_, rfl⟩"]
FAILS = ["by decide", "by grind"]
# for structures that come from Mathlib
SAMPLES_MATHLIB = ["0", "1", "2"]
HOLDS_MATHLIB = ["by (repeat intro); beta_reduce; ring", "by (repeat intro); simp", "fun _ _ => ⟨_, rfl⟩", "fun _ => ⟨_, rfl⟩"]


def lean_name(kind: str, prop: str, imports: list[str]) -> str:
	"""Core Lean has a WellFounded and an Empty of its own."""
	name = pascal(prop)
	return f"{pascal(kind)}.{name}" if imports or name in ("WellFounded", "Empty") else name


def path_of(key: str):
	return LEAN / "Proofs" / (snake(key) + ".lean")


def attempts(expression: str, mathlib: bool) -> list[tuple[bool, str]]:
	if mathlib:
		return [(True, t) for t in HOLDS_MATHLIB] + [
			(False, f"fun h => absurd (h {' '.join(values)}) (by norm_num)")
			for count in (1, 2, 3) for values in itertools.product(SAMPLES_MATHLIB, repeat=count)]
	result = [(True, t) for t in HOLDS] + [(False, t) for t in FAILS]
	for type_name, samples in SAMPLES.items():
		if type_name in expression:
			for count in (1, 2, 3, 4):
				for values in itertools.product(samples[: 3 if count < 4 else 2], repeat=count):
					result.append((False, f"fun h => absurd (h {' '.join(values)}) (by decide)"))
	return result


def header(kind: str, imports: list[str]) -> tuple[list[str], str]:
	"""Mathlib has a Group and an Idempotent of its own, so its files say Binary.Group."""
	return [*(f"import {m}" for m in imports), "import Odbas"], "open Odbas" + ("" if imports else f" Odbas.{pascal(kind)}")


def settle(kind: str, expression: str, properties: list[str], imports: list[str]) -> dict[str, tuple[bool, str]]:
	"""Compile every attempt as an anonymous example and keep the first that Lean accepts."""
	head, opened = header(kind, imports)
	lines = [*head, opened, "set_option maxRecDepth 2000"]
	index: dict[int, tuple[str, bool, str]] = {}
	for prop in properties:
		for holds, proof in attempts(expression, bool(imports)):
			lines.append(f"example : {'' if holds else '¬ '}{lean_name(kind, prop, imports)} {expression} := {proof}")
			index[len(lines)] = (prop, holds, proof)
	scratch = ROOT / "build" / "scaffold.lean"
	scratch.parent.mkdir(exist_ok=True)
	scratch.write_text("\n".join(lines) + "\n", encoding="utf-8")
	output = subprocess.run(["lake", "env", "lean", "-DmaxErrors=0", str(scratch)], cwd=LEAN, capture_output=True, text=True)
	log = output.stdout + output.stderr
	failed = {int(n) for n in re.findall(r"scaffold\.lean:(\d+):\d+: error", log)}
	if not failed and "error" in log:
		sys.exit(log)
	settled: dict[str, tuple[bool, str]] = {}
	for line, (prop, holds, proof) in index.items():
		if line not in failed and prop not in settled:
			settled[prop] = (holds, proof)
	return settled


def main() -> None:
	parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
	parser.add_argument("algebra", nargs="*")
	parser.add_argument("--write", action="store_true")
	parser.add_argument("--list", action="store_true")
	args = parser.parse_args()
	catalogue = load()
	if args.list:
		for key, algebra in catalogue.algebras.items():
			if "lean" in algebra and not path_of(key).exists():
				print(key)
		return
	source = (LEAN / "Odbas").glob("*.lean")
	defined = {name for file in source for name in re.findall(rf"^abbrev (\w+)", file.read_text(encoding="utf-8"), re.M)}
	for key in args.algebra:
		algebra = catalogue.algebras.get(key) or sys.exit(f"{key}: no such algebra")
		if "lean" not in algebra:
			sys.exit(f'{key}: say in data/algebras.toml which Lean expression it is')
		kind = algebra["kind"]
		structure = catalogue.structures[algebra["structure"]]
		if "lean_parameters" in structure:
			sys.exit(f"{key}: a structure with parameters needs a human; see proofs/lean/Odbas/Generic.lean")
		imports = structure.get("lean_imports", [])
		if imports:
			imports = [*imports, "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Ring"]
		file = path_of(key)
		done = set(re.findall(r"^theorem (\w+)", file.read_text(encoding="utf-8"), re.M)) if file.exists() else set()
		todo = [p.split("/")[1] for p, entry in catalogue.properties.items() if p.startswith(kind + "/")
			and "all_of" not in entry and "any_of" not in entry]
		todo = [p for p in todo if pascal(p) in defined and snake(p) not in done]
		settled = settle(kind, algebra["lean"], todo, imports)
		signs = ", ".join(catalogue.operations[o]["symbol"] for o in algebra["operations"])
		namespace = snake(key).replace("/", ".")
		text = ""
		if not file.exists():
			head, opened = header(kind, imports)
			text += "\n".join(head) + f"\n\n/-! ({structure['symbol']}, {signs}) -/\n\nnamespace {namespace}\n{opened}\n\n"
		for prop, (holds, proof) in settled.items():
			head = f"theorem {snake(prop)} : {'' if holds else '¬ '}{lean_name(kind, prop, imports)} {algebra['lean']} :="
			text += f"{head} {proof}\n" if len(head + proof) < 98 else f"{head}\n  {proof}\n"
		missing = [p for p in todo if p not in settled]
		if missing:
			text += "\n-- Not proved here, though the rules may settle it: " + ", ".join(missing) + "\n"
		if not file.exists():
			text += f"\nend {namespace}\n"
		if args.write and not file.exists():
			file.parent.mkdir(parents=True, exist_ok=True)
			file.write_text(text, encoding="utf-8")
			print(f"{file.relative_to(ROOT)}: {len(settled)} settled, {len(missing)} left")
		else:
			print(text)


if __name__ == "__main__":
	main()
