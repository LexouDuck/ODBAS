#!/usr/bin/env python3
"""
Which algebras behave alike, going by their properties alone. `make db` puts the answer in the
database, for the end of the pages. To look at it from here:

	make similar                      how many look-alikes there are, and the most surprising ones
	make similar OF=binary/int/add    those of an algebra
	make similar OF=int               those of a structure

A plain tally would not do: most algebras lack most properties, so that any two of them agree on more than half.
So an answer counts for as much as it is rare among the algebras of the same kind:
the fact that two operations are both groups says a lot, but the fact that neither is says little.
With I(x) = −log(how often x is the answer), the similarity of a and b is, over the properties that are known of both,

	sum of I(a) + I(b) where a and b agree  /  sum of I(a) + I(b)

This is the measure of Lin (1998), "An information-theoretic definition of similarity".
"""
from __future__ import annotations

import sqlite3
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import log
from typing import Iterator, NamedTuple

from catalogue import KINDS, ROOT

THRESHOLD = 0.8  # what is less similar than this is not kept
Answers = dict[str, str]  # by property: "associative", or "2.associative" for the second operation of a pair

# Two answers that are close, though not the same.
CLOSE = {frozenset(pair): 0.5 for pair in (("holds", "where-defined"), ("holds", "nearly"), ("nearly", "fails"))}

# Structures are compared by the operations that both have. Some say nothing, since every structure has them
# (=, ≠, the identity function), and both must have a good part of what the smaller one has.
COMMON_TO = 1 / 2
SHARED, SHARED_PART = 3, 1 / 2


class Similar(NamedTuple):
	other: str
	score: float    # from 0 to 1
	alike: int      # how many answers are the same
	compared: int   # out of how many
	differences: list[str]


def weights(algebras: dict[str, Answers]) -> dict[tuple[str, str], float]:
	"""What each answer to each question tells. All of the algebras are of the same kind."""
	asked = Counter(p for answers in algebras.values() for p in answers)
	given = Counter(answer for answers in algebras.values() for answer in answers.items())
	return {(p, status): -log(n / asked[p]) for (p, status), n in given.items()}


def tally(a: Answers, b: Answers, weight: dict[tuple[str, str], float]) -> tuple[float, float, int, list[str]]:
	"""How much agrees and how much there is, how many answers were compared, and which ones differ."""
	agreed = total = 0.0
	compared, differences = 0, []
	for p, x in a.items():
		if (y := b.get(p)) is None:
			continue
		compared += 1
		w = weight[p, x] + weight[p, y]
		total += w
		if x == y:
			agreed += w
		else:
			agreed += w * CLOSE.get(frozenset((x, y)), 0)
			differences.append(p)
	return agreed, total, compared, differences


def ranked(found: dict[str, list[Similar]], order: dict[str, int], family) -> dict[str, list[Similar]]:
	"""The closest first. Of those that are as close as each other, one of each family first: after (ℤ, +),
	(ℝ*, ×) tells more than (ℚ, +), (ℝ, +), (ℂ, +)…"""
	result = {}
	for key, others in found.items():
		others.sort(key=lambda s: (-round(s.score, 6), order[s.other]))
		seen: Counter = Counter()
		places = {}
		for s in others:
			group = round(s.score, 6), family(s.other)
			places[s.other] = seen[group]
			seen[group] += 1
		result[key] = sorted(others, key=lambda s: (-round(s.score, 6), places[s.other], order[s.other]))
	return result


def similar_algebras(algebras: dict[str, Answers], threshold: float = THRESHOLD) -> dict[str, list[Similar]]:
	"""For each algebra, by its name (kind/structure/operation), those that behave like it."""
	by_kind: dict[str, dict[str, Answers]] = defaultdict(dict)
	for key, answers in algebras.items():
		by_kind[key.split("/")[0]][key] = answers
	found: dict[str, list[Similar]] = {key: [] for key in algebras}
	for group in by_kind.values():
		weight = weights(group)
		for a, b in combinations(group, 2):
			agreed, total, compared, differences = tally(group[a], group[b], weight)
			# where every algebra gives the same answers, there is nothing to tell them apart
			score = agreed / total if total else 1.0
			if compared and score >= threshold:
				found[a].append(Similar(b, score, compared - len(differences), compared, differences))
				found[b].append(Similar(a, score, compared - len(differences), compared, differences))
	return ranked(found, {key: i for i, key in enumerate(algebras)}, lambda key: key.split("/")[2])


def similar_structures(algebras: dict[str, Answers], structures: list[str], threshold: float = THRESHOLD) -> dict[str, list[Similar]]:
	"""For each structure, those on which the same operations behave in the same way."""
	single = [kind for kind, parts in KINDS.items() if len(parts) == 1]  # a pair would count its operations twice
	weight = {kind: weights({k: v for k, v in algebras.items() if k.startswith(f"{kind}/")}) for kind in single}
	on: dict[str, dict[tuple[str, str], Answers]] = {s: {} for s in structures}
	for key, answers in algebras.items():
		kind, structure, operation = key.split("/")
		if kind in single:
			on[structure][kind, operation] = answers
	spread = Counter(operation for has in on.values() for operation in has)
	telling = {s: {o: v for o, v in has.items() if spread[o] <= COMMON_TO * len(structures)} for s, has in on.items()}
	found: dict[str, list[Similar]] = {s: [] for s in structures}
	for a, b in combinations(structures, 2):
		shared = telling[a].keys() & telling[b].keys()
		smaller = min(len(telling[a]), len(telling[b]))
		if not smaller or len(shared) < max(min(SHARED, smaller), 2, SHARED_PART * smaller):
			continue
		agreed = total = 0.0
		compared, differences = 0, []
		for kind, operation in sorted(shared):
			x, y, n, differ = tally(telling[a][kind, operation], telling[b][kind, operation], weight[kind])
			agreed, total, compared = agreed + x, total + y, compared + n
			differences += [f"{kind}/{operation}/{p}" for p in differ]
		if total and agreed / total >= threshold:
			for s, other in ((a, b), (b, a)):
				found[s].append(Similar(other, agreed / total, compared - len(differences), compared, differences))
	return ranked(found, {s: i for i, s in enumerate(structures)}, lambda s: s)


def read(db: sqlite3.Connection) -> tuple[dict[str, Answers], list[str]]:
	"""What is known of each algebra, and of each of its operations by itself, and the structures.
	Properties that are made of others are left out: they would count twice."""
	facts: dict[str, Answers] = {slug: {} for slug, in db.execute("SELECT slug FROM algebra ORDER BY id")}
	for algebra, prop, status in db.execute("""
		SELECT a.slug, p.slug, x.status FROM assertion x JOIN algebra a ON a.id = x.algebra_id JOIN property p ON p.id = x.property_id
		WHERE NOT p.composite AND x.status NOT IN ('open', 'not-applicable') ORDER BY a.id, p.id"""):
		facts[algebra][prop] = status
	algebras = {key: dict(answers) for key, answers in facts.items()}
	for key, number, part in db.execute("""
		SELECT a.slug, ao.position, o.kind || '/' || s.slug || '/' || o.slug
		FROM algebra a JOIN structure s ON s.id = a.structure_id JOIN algebra_operation ao ON ao.algebra_id = a.id JOIN operation o ON o.id = ao.operation_id
		ORDER BY a.id, ao.position"""):
		if part != key:
			algebras[key] |= {f"{number}.{p}": status for p, status in facts[part].items()}
	return algebras, [slug for slug, in db.execute("SELECT slug FROM structure ORDER BY id")]


def rows(db: sqlite3.Connection) -> Iterator[tuple]:
	"""For the table "similar" of tools/schema.sql."""
	algebras, structures = read(db)
	for name, found in (("structure", similar_structures(algebras, structures)), ("algebra", similar_algebras(algebras))):
		number = dict(db.execute(f"SELECT slug, id FROM {name}"))
		for key, others in found.items():
			for position, s in enumerate(others, 1):
				yield name, number[key], position, number[s.other], int(s.score * 1000) / 10, s.alike, s.compared, " ".join(s.differences)


def main(of: str | None) -> None:
	db = sqlite3.connect(f"file:{ROOT / 'public' / 'odbas.db'}?mode=ro", uri=True)
	algebras, structures = read(db)
	symbol = dict(db.execute("SELECT slug, symbol FROM algebra")) | dict(db.execute("SELECT slug, symbol FROM structure"))
	found = similar_algebras(algebras) | similar_structures(algebras, structures)
	if of:
		if of not in found:
			sys.exit(f"error: there is no {of!r}: write an algebra as kind/structure/operation, or a structure")
		for s in found[of]:
			print(f"{int(s.score * 1000) / 10:5.1f} %  {s.alike}/{s.compared}  {symbol[s.other]}  ({s.other})", f"  differ: {', '.join(s.differences[:6])}{'…' * (len(s.differences) > 6)}" if s.differences else "")
		if not found[of]:
			print(f"Nothing is similar to {symbol[of]} at {THRESHOLD:.0%} or more.")
		return
	pairs = sum(map(len, found.values())) // 2
	print(f"{pairs} pairs are similar at {THRESHOLD:.0%} or more; {sum(not v for v in found.values())} algebras and structures are like no other.\n")
	print("The same answers to every question, for operations that are not the same:")
	twins: dict[tuple, dict[str, str]] = defaultdict(dict)
	for key, answers in algebras.items():
		if answers:
			twins[key.split("/")[0], *sorted(answers.items())].setdefault(key.split("/")[2], symbol[key])
	for group in twins.values():
		if len(group) > 1:
			print("  " + "  ".join(group.values()))


if __name__ == "__main__":
	try:
		main(sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] else None)
	except BrokenPipeError:  # "make similar | head"
		sys.stderr.close()
