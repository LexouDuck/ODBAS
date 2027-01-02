"""What the tools must get right for the database to be trusted. Needs no prover."""
from __future__ import annotations

import gzip
import re
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import build_db
import catalogue
import definitions
import elements
import similar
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

	def test_an_operation_can_have_parameters(self):
		c = small(PROPERTIES, [], {F: {"operations": ["f"], "parameters": ["condition φ"]}})
		self.assertNotIn("either", self.learn({"a": False, "b": False}, c=c)[0])
		c.structures["s"]["parameters"] = ["n ≥ 1"]
		self.assertEqual(c.parameters(F), ["n ≥ 1", "condition φ"])

	def test_contradiction_is_reported(self):
		_, broken = self.learn({"closed": True, "a": True, "c": False}, ["a => c"])
		self.assertEqual([rule.text for rule, _, _ in broken], ["a => c"])

	def test_pair_uses_its_halves(self):
		properties = PROPERTIES | {"pair/ring": {"name": "ring", "all_of": ["1.a", "2.b"]}}
		c = small(properties, [], {"pair/s/f-g": {"operations": ["f", "g"]}})
		deduction = build_db.Deduction(c, build_db.all_rules(c, {}))
		deduction.learn({("binary/s/f", "a"): True, ("binary/s/g", "b"): True})
		self.assertIs(deduction.truth["pair/s/f-g", "ring"], True)


class Grades(unittest.TestCase):
	def grade(self, facts: dict[str, bool], near: dict = {}, c: Catalogue | None = None) -> dict[str, tuple]:
		c = c or small(PROPERTIES | {"binary/all": {"name": "all", "all_of": ["a", "b"]}}, [])
		rules = build_db.all_rules(c, {})
		deduction = build_db.Deduction(c, rules)
		deduction.learn({(F, p): v for p, v in facts.items()})
		grades = build_db.Grades(c, deduction, rules, {(F, p): v for p, v in near.items()})
		return {p: grades.of((F, p)) for _, p in deduction.truth}

	def test_the_same_exception_for_all_parts(self):
		zero, one, several = ("nearly", "except 0"), ("nearly", "except 1"), ("nearly", "not unique")
		facts = {"closed": True, "a": False, "b": False}
		self.assertEqual(self.grade(facts, {"a": zero, "b": zero})["all"], zero)
		self.assertEqual(self.grade(facts | {"b": True}, {"a": zero})["all"], zero)
		self.assertEqual(self.grade(facts, {"a": zero, "b": one})["all"], ("fails", None))
		self.assertEqual(self.grade(facts, {"a": zero})["all"], ("fails", None))
		self.assertEqual(self.grade(facts | {"b": True}, {"a": several})["all"], ("fails", None))

	def test_where_it_is_defined(self):
		self.assertEqual(self.grade({"closed": False, "a": True, "b": True})["all"], ("where-defined", None))
		self.assertEqual(self.grade({"closed": True, "a": True, "b": True})["all"], ("holds", None))
		c = small({**PROPERTIES, "binary/a": {"name": "a", "defined": True}}, [])
		self.assertEqual(self.grade({"closed": False, "a": True}, c=c)["a"], ("holds", None))

	def test_a_near_miss_is_no_hit(self):
		with self.assertRaises(DataError):
			self.grade({"closed": True, "a": True}, {"a": ("nearly", "except 0")})
		c = small(PROPERTIES, [])
		c.structures["s"]["cardinality_class"] = "finite"
		with self.assertRaises(DataError):
			self.grade({"closed": True, "a": False}, {"a": ("nearly", "except 0")}, c)


class Data(unittest.TestCase):
	def test_typos_are_refused(self):
		c = small(PROPERTIES, [])
		with self.assertRaises(DataError):
			catalogue.parse_rule(c, "binary", "a => nonsense")
		with self.assertRaises(DataError):
			catalogue.add_algebra(c, "binary/s/nonsense", {}, "test")
		with self.assertRaises(DataError):
			catalogue.add_algebra(c, "pair/s/f-g", {}, "test")

	def test_see_also_goes_both_ways(self):
		c = small(PROPERTIES, [])
		c.structures.update(t={}, u={})
		links = catalogue.see_also(c, {"structures": [["s", "t"], ["u", "s", "t"]]})["structures"]
		self.assertEqual(links, {"s": ["t", "u"], "t": ["s", "u"], "u": ["s", "t"]})
		with self.assertRaises(DataError):
			catalogue.see_also(c, {"structures": [["s", "nonsense"]]})

	def test_rule_names(self):
		self.assertEqual(catalogue.rule_name("2.commutative & !left-x => y"), "second_commutative_and_not_left_x_imp_y")


class Definitions(unittest.TestCase):
	def test_variables(self):
		say = lambda definition, **more: catalogue.variables({"definition": definition, **more})
		self.assertEqual(say("(a ○ b) ○ c = a ○ (b ○ c)"), "a, b, c")
		self.assertEqual(say("∃!(e ∈ S), ∀(a ∈ S), a ○ e = a"), "")
		self.assertEqual(say("∃(n ∈ ℕ), aⁿ = e", where={"e": "neutral"}), "a")
		self.assertEqual(say("lim_{x→a} f(x) = f(a)"), "a")
		self.assertEqual(say("reflexive ∧ transitive"), "")

	def test_as_many_variables_as_in_lean(self):
		"""The definitions in ordinary notation must not lose a quantifier."""
		c = catalogue.load()
		for key, language, source, _, partial, near_miss in build_db.formal_definitions(c):
			entry = c.properties[key]
			if language == "lean" and not partial and not near_miss and "all_of" not in entry and "any_of" not in entry and not {"variables", "where"} & entry.keys():
				first = re.search(r":=\s*∀ ([a-z ]+),", source)
				expected = len(first[1].split()) if first else 0
				found = catalogue.variables(entry)
				self.assertEqual(len(found.split()), expected, f"{key}: {entry.get('definition')!r} has {found!r}")


class DefinitionsInLean(unittest.TestCase):
	def test_only_what_matters(self):
		self.assertEqual(definitions.tidy("""/-- The sum.

Implemented in C. -/
/- Do not touch. -/
@[extern "lean_add", to_additive /-- as in l[0] -/]
protected def add : (@& Nat) → @& Nat → Nat
  | a, 0 => a"""), "/-- The sum. -/\ndef add : Nat → Nat → Nat\n  | a, 0 => a")

	def test_fields_of_an_instance(self):
		ring = "instance : Ring A where\n  add a b :=\n    a\n  mul a b := b\n  add_comm := by simp"
		self.assertEqual(definitions.tidy(ring, ["add"]), "instance : Ring A where\n  add a b :=\n    a\n  -- …")
		self.assertEqual(definitions.tidy(ring, ["lt"]), ring)

	def test_made_by_lean(self):
		lines = ["", "@[to_additive]", "def mul := 1", "", "def P := 2", "deriving Add, Mul"]
		self.assertEqual(definitions.declaration(lines, 2, 2), (2, 3))
		self.assertEqual(definitions.declaration(lines, 6, 6), (5, 6))
		self.assertEqual(definitions.declaration(lines, 5, 5), (5, 5))

	def test_what_a_proof_refers_to(self):
		self.assertEqual(definitions.referred("theorem a : ¬ Constant Real.sinh := not_constant Real.sinh_strictMono"), {"not_constant", "Real.sinh_strictMono"})
		self.assertEqual(definitions.referred("theorem a : P (n := b) :=\n  c.1 -- as d"), {"c.1"})
		self.assertEqual(definitions.referred("theorem a : P := by" + 5 * "\n  simp"), set())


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
					WHERE coalesce(evidence, '') = 'derived' <> (rule_id IS NOT NULL)""").fetchone(), (0,))

	def test_the_small_database_only_lacks_the_proofs(self):
		with tempfile.TemporaryDirectory() as folder:
			whole, small = Path(folder, "1.db"), Path(folder, "new", "facts.db.gz")
			build_db.build(whole)
			build_db.build_facts(whole, small)
			opened = Path(folder, "2.db")
			opened.write_bytes(gzip.decompress(small.read_bytes()))
			tables = "SELECT name FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%'"
			with sqlite3.connect(whole) as a, sqlite3.connect(opened) as b:
				self.assertEqual({t for t, in a.execute(tables)} - {t for t, in b.execute(tables)}, set(build_db.PROOFS))
				for table, in b.execute(tables):
					self.assertEqual(a.execute(f"SELECT * FROM {table}").fetchall(), b.execute(f"SELECT * FROM {table}").fetchall(), table)

	def test_builds_before_any_proof_is_checked(self):
		"""As in a fresh clone, where there is no build/ yet."""
		with tempfile.TemporaryDirectory() as folder, mock.patch.object(build_db, "BUILD", Path(folder, "build")):
			build_db.build(Path(folder, "1.db"))
			with sqlite3.connect(Path(folder, "1.db")) as db:
				self.assertEqual(db.execute("SELECT count(*) FROM assertion WHERE evidence = 'proved'").fetchone(), (0,))
				self.assertGreater(db.execute("SELECT count(*) FROM algebra").fetchone()[0], 0)


class Elements(unittest.TestCase):
	def test_ordinary_notation(self):
		c = catalogue.load()
		for algebra, lean, said in (
			("binary/int/add", "b.add (-a)", "b − a"),
			("binary/real/add", "-a + b", "b − a"),
			("binary/symmetric/op", "b * a⁻¹", "b · a⁻¹"),
			("binary/real/mean", "2 * b - a", "2b − a"),
			("binary/fp/min", "↑(p - 1)", "p − 1"),
			("binary/octonion-unit/mul", "b * ⟨(↑a)⁻¹, ⋯⟩", "b × a⁻¹"),
			("binary/trit/min", "Odbas.Trit.«2»", "2"),
			("binary/set/symm-diff", "b \\ a ∪ a \\ b", "a ▵ b"),
			("binary/bool/and", "true", "T"),
			("binary/bits/xor", "Odbas.Bits.each xor b a", "a ⊻ b"),
			("endorelation/open-sets/subset", "a ⊔ b", "a ∪ b"),
		):
			self.assertEqual(elements.ordinary(c, algebra, lean), said)

	def test_a_proof_is_put_together(self):
		"""With the rule, for what is derived."""
		c = small({f"binary/{p}": {"name": p, "definition": "∃!(e ∈ S), …"} for p in ("closed", "a", "b")}, ["a => b"])
		proofs = [{"algebra": F, "property": p, "verdict": "holds", "name": f"f.{p}"} for p in ("closed", "a")]
		terms = elements.Terms(c, proofs, [{"name": f"rules.binary.{c.rules['binary'][0].id}"}])
		self.assertIn((F, "b"), terms.facts())
		self.assertEqual(terms.of((F, "a")), "(f.a)")
		self.assertEqual(terms.of((F, "b")), "(rules.binary.a_imp_b _ (f.a))")

	def test_when_it_is_the_only_one(self):
		"""For a property with ∃, it takes another one that holds."""
		c = small({f"binary/{p}": {"name": p} for p in ("closed", "b")} | {"binary/a": {"name": "a", "definition": "∃(x ∈ S), …", "only_when": ["b"]}}, [])
		self.assertFalse(elements.has_element(c, {(F, "a"): True}, (F, "a")))
		self.assertTrue(elements.has_element(c, {(F, "a"): True, (F, "b"): True}, (F, "a")))
		self.assertFalse(elements.has_element(c, {(F, "a"): False, (F, "b"): True}, (F, "a")))
		self.assertEqual(catalogue.only_name("has-least", "anti-symmetric"), "anti_symmetric_imp_only_has_least")
		self.assertEqual(catalogue.only_name("absorbant", "always"), "only_absorbant")

	def test_which_element(self):
		"""Of ∃ e, … ∧ ∀ a, ∃ b, a + b = e, it is b."""
		properties = catalogue.load().properties
		self.assertEqual([elements.steps(properties[p]) for p in ("binary/unital", "binary/absorbant", "binary/inversible", "pair/non-zero-inversible")], [0, 0, 1, 2])

	def test_two_elements(self):
		definition = "(∃!(x ∈ S), x ○ a = b) ∧ (∃!(y ∈ S), a ○ y = b)"
		self.assertEqual(build_db.both_elements(definition, ["b + a", "a − b"], False), "x = b + a, y = a − b")
		self.assertEqual(build_db.both_elements(definition, ["b × a⁻¹", "a⁻¹ × b"], True), "b × a⁻¹")
		self.assertIsNone(build_db.both_elements(definition, ["b", None], True))


class Similarity(unittest.TestCase):
	common = {f"binary/x{i}/f": {"group": "fails", "closed": "holds"} for i in range(8)}

	def find(self, algebras: dict, threshold: float = 0.0):
		return {key: {s.other: s for s in others} for key, others in similar.similar_algebras(algebras, threshold).items()}

	def test_a_rare_answer_counts_for_more(self):
		found = self.find(self.common | {
			"binary/a/f": {"group": "holds", "closed": "holds"}, "binary/b/f": {"group": "holds", "closed": "fails"},
			"binary/c/f": {"group": "fails", "closed": "fails"}})
		a, b = found["binary/a/f"]["binary/b/f"], found["binary/b/f"]["binary/a/f"]
		self.assertEqual((a.score, a.alike, a.compared, a.differences), (b.score, 1, 2, ["closed"]))
		# in both cases one answer of two is the same, but few are groups
		self.assertGreater(a.score, found["binary/x0/f"]["binary/a/f"].score)

	def test_the_same_answers_are_fully_similar(self):
		found = self.find(self.common | {"binary/a/f": {"group": "holds"}, "binary/b/g": {"group": "holds", "closed": "fails"}}, 0.8)
		self.assertEqual(found["binary/a/f"]["binary/b/g"].score, 1)  # over what is known of both
		self.assertEqual(found["binary/a/f"]["binary/b/g"].compared, 1)
		self.assertNotIn("binary/x0/f", found["binary/a/f"])

	def test_nearly_is_halfway(self):
		scores = [self.find(self.common | {"binary/a/f": {"group": "holds"}, "binary/b/f": {"group": other}})["binary/a/f"]["binary/b/f"].score for other in ("holds", "nearly", "fails")]
		self.assertEqual(scores, [1, 0.5, 0])

	def test_other_operations_come_early_among_equals(self):
		found = similar.similar_algebras(self.common | {"binary/y/g": {"group": "fails", "closed": "holds"}})
		self.assertEqual([s.other for s in found["binary/x0/f"]][:2], ["binary/x1/f", "binary/y/g"])

	def test_structures_need_enough_in_common(self):
		answers = lambda x: {"group": x}
		algebras = {f"binary/{s}/{o}": answers(x) for s, o, x in (
			("a", "f", "holds"), ("a", "g", "fails"), ("a", "h", "holds"), ("b", "f", "holds"), ("b", "g", "fails"), ("b", "h", "holds"), ("c", "f", "holds"))}
		found = similar.similar_structures(algebras, list("abcdefg"))
		self.assertEqual([s.other for s in found["a"]], ["b"])
		self.assertEqual(found["c"], [])


if __name__ == "__main__":
	unittest.main()
