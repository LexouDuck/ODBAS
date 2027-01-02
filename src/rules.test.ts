import assert from "node:assert/strict";
import { test } from "node:test";
import { Evaluation, read } from "./rules.ts";

const on = (slug: string, operations: string, parameters: string | null = null) => ({ slug, symbol: slug, operations, parameters });
const names = (list: { slug: string }[]) => list.map((a) => a.slug.split("/")[1]);

test("rules and definitions are read", () => {
	assert.deepEqual(read("a & !b-c => d").premises.map((x) => [x.slug, x.holds]), [["a", true], ["b-c", false]]);
	assert.equal(read("a & !b-c => d").conclusion.slug, "d");
	const ring = read("ring = 1.group ∧ 2.monoid ∧ distributive");
	assert.deepEqual(ring.premises.map((x) => [x.positions, x.slug]), [[[0], "group"], [[1], "monoid"], [[], "distributive"]]);
	assert.equal(read("x = a ∨ ¬b").any, true);
});

test("which conditions are needed", () => {
	const say = (algebra: string, answers: Record<string, string>) => Object.entries(answers).map(([property, status]) => ({ algebra: `binary/${algebra}/o`, property, status: status as "holds" }));
	const facts = [
		...say("all", { closed: "holds", a: "holds", b: "holds", c: "holds" }),
		...say("lacks-b", { closed: "holds", a: "holds", b: "fails", c: "fails" }),
		...say("has-c", { closed: "holds", a: "fails", b: "holds", c: "holds" }),
		...say("partial", { closed: "fails", a: "holds", b: "fails", c: "fails" }),
		...say("family", { closed: "holds", a: "holds", b: "fails", c: "fails" })];
	const algebras = ["all", "lacks-b", "has-c", "partial", "family"].map((s) => on(`binary/${s}/o`, "o", s === "family" ? "n" : null));
	const rule = read("a & b => c"), evaluation = new Evaluation("binary", rule, algebras, facts, true);
	assert.deepEqual(names(evaluation.examples()), ["all"]);
	assert.deepEqual(names(evaluation.without(rule.premises[1])), ["lacks-b"]);
	assert.deepEqual(names(evaluation.without(rule.premises[0])), []);
	assert.deepEqual(names(evaluation.converse()), ["has-c"]);
});

test("the operations of a pair one by one", () => {
	const facts = [{ algebra: "binary/s/f", property: "closed", status: "holds" as const }, { algebra: "binary/s/g", property: "closed", status: "holds" as const },
		{ algebra: "binary/s/g", property: "unital", status: "holds" as const }, { algebra: "pair/s/f-g", property: "x", status: "holds" as const }];
	assert.deepEqual(names(new Evaluation("pair", read("x => 2.unital"), [on("pair/s/f-g", "f g")], facts, true).examples()), ["s"]);
});
