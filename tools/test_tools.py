"""What the tools must get right for the database to be trusted. Needs no prover."""
from __future__ import annotations

import sqlite3
import tempfile
import unittest
from pathlib import Path

import build_db
import catalogue
from catalogue import Catalogue, DataError


def small(properties: dict, rules: list[str], algebras: dict | None = None) -> Catalogue:
	structure = {"s": {"symbol": "S", "name": "S"}}
	operations = {f"binary/{o}": {"symbol": o, "name": o} for o in ("f", "g")}
	c = Catalogue(structure, operations, properties, {}, {k: [] for k in catalogue.KINDS})
	for key, entry in (algebras or {"binary/s/f": {}}).items():
		catalogue.add_algebra(c, key, entry, "test")
	c.rules["binary"] = [catalogue.parse_rule(c, "binary", r) for r in rules]
	return c


F = "binary/s/f"
PROPERTIES = {f"binary/{p}": {"name": p} for p in ("closed", "a", "b", "c")} | {
	"binary/both": {"name": "both", "all_of": ["a", "!b"]}, "binary/either": {"name": "either", "any_of": ["a", "b"]}}


class Deduction(unittest.TestCase):
	def learn(self, facts: dict[str, bool], rules: list[str] = [], c: Catalogue | None = None):
		c = c or small(PROPERTIES, rules)
		deduction = build_db.Deduction(c, build_db.all_rules(c, {}))
		broken = deduction.learn({(F, p): v for p, v in facts.items()})
		return {p: v for (a, p), v in deduction.truth.items() if a == F}, broken

	def test_definition_both_ways(self):
		self.assertIs(self.learn({"a": True, "b": False})[0]["both"], True)
		self.assertIs(self.learn({"b": True})[0]["both"], False)
		self.assertEqual(self.learn({"both": True})[0], {"both": True, "a": True, "b": False, "either": True})

	def test_unknown_stays_unknown(self):
		# The spreadsheet's formulas answered "x" here, for lack of an "o".
		self.assertNotIn("both", self.learn({"a": True})[0])
		self.assertNotIn("either", self.learn({"a": False})[0])

	def test_contraposition(self):
		truth, _ = self.learn({"closed": True, "a": True, "c": False}, ["a & b => c"])
		self.assertIs(truth["b"], False)

	def test_theorems_need_a_total_operation(self):
		self.assertNotIn("c", self.learn({"a": True}, ["a => c"])[0])
		self.assertNotIn("c", self.learn({"closed": False, "a": True}, ["a => c"])[0])
		self.assertIs(self.learn({"closed": True, "a": True}, ["a => c"])[0]["c"], True)

	def test_family_fails_for_some_parameter_only(self):
		c = small(PROPERTIES, ["a & b => c", "a & !b => c"])
		c.structures["s"]["parameters"] = ["n ≥ 1"]
		# a fails for some n and b for some other: "either" may still hold for all of them
		self.assertNotIn("either", self.learn({"a": False, "b": False}, c=c)[0])
		self.assertNotIn("c", self.learn({"closed": True, "a": True, "b": False}, c=c)[0])
		self.assertIs(self.learn({"closed": True, "a": True, "c": False}, c=c)[0]["b"], False)
		self.assertIs(self.learn({"a": False}, c=c)[0]["both"], False)

	def test_contradiction_is_reported(self):
		_, broken = self.learn({"closed": True, "a": True, "c": False}, ["a => c"])
		self.assertEqual([rule.text for rule, _, _ in broken], ["a => c"])

	def test_pair_uses_its_halves(self):
		properties = PROPERTIES | {"pair/ring": {"name": "ring", "all_of": ["1.a", "2.b"]}}
		c = small(properties, [], {"pair/s/f-g": {"operations": ["f", "g"]}})
		deduction = build_db.Deduction(c, build_db.all_rules(c, {}))
		deduction.learn({("binary/s/f", "a"): True, ("binary/s/g", "b"): True})
		self.assertIs(deduction.truth["pair/s/f-g", "ring"], True)


class Data(unittest.TestCase):
	def test_typos_are_refused(self):
		c = small(PROPERTIES, [])
		with self.assertRaises(DataError):
			catalogue.parse_rule(c, "binary", "a => nonsense")
		with self.assertRaises(DataError):
			catalogue.add_algebra(c, "binary/s/nonsense", {}, "test")
		with self.assertRaises(DataError):
			catalogue.add_algebra(c, "pair/s/f-g", {}, "test")

	def test_rule_names(self):
		self.assertEqual(catalogue.rule_name("2.commutative & !left-x => y"), "second_commutative_and_not_left_x_imp_y")


class Repository(unittest.TestCase):
	def test_builds_the_same_file_twice(self):
		with tempfile.TemporaryDirectory() as folder:
			first, second = Path(folder, "1.db"), Path(folder, "2.db")
			build_db.build(first)
			build_db.build(second)
			self.assertEqual(first.read_bytes(), second.read_bytes())
			with sqlite3.connect(first) as db:
				self.assertEqual(db.execute("PRAGMA integrity_check").fetchone(), ("ok",))
				# every deduced value can explain itself
				self.assertEqual(db.execute("""SELECT count(*) FROM assertion LEFT JOIN derivation USING (algebra_id, property_id)
					WHERE (evidence IN ('derived', 'inferred')) <> (rule_id IS NOT NULL)""").fetchone(), (0,))


if __name__ == "__main__":
	unittest.main()
