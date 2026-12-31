import assert from "node:assert/strict";
import { test } from "node:test";
import { formulate } from "./formulation.ts";
import { KINDS } from "./model.ts";

const say = (definition: string, structure: string, ...operations: string[]) =>
	formulate(definition, structure, operations).map((part) => part.text).join("");

test("binary operations and relations", () => {
	assert.equal(say("∃!(e ∈ S), a ○ e = a = e ○ a", "𝔹", "⇒"), "∃!(e ∈ 𝔹), a ⇒ e = a = e ⇒ a");
	assert.equal(say("(a ○ b) ∧ (b ○ c) ⇒ (a ○ c)", "ℕ", "≤"), "(a ≤ b) ∧ (b ≤ c) ⇒ (a ≤ c)");
	assert.equal(say("a ○ b = b ○ a", "ℕ", "gcd"), "a gcd b = b gcd a");
});

test("only what was filled in is marked", () => {
	assert.deepEqual(formulate("(a ○ b) ⇒ (b ○ a)", "𝔹", ["⇒"]).filter((part) => part.own).map((part) => part.text), ["⇒", "⇒"]);
});

test("S is replaced as a name, not as a letter", () => {
	assert.equal(say("(x ○ a) in obj(Set) and S", "Set", "⊆"), "(x ⊆ a) in obj(Set) and Set");
	assert.equal(say("f ∈ C¹(S,S)", "ℝ", "sin"), "sin ∈ C¹(ℝ,ℝ)");
	assert.equal(say("∀(μ ∈ Sⁿ→?)", "ℕ", "="), "∀(μ ∈ ℕⁿ→?)");
});

test("the successor function is called S as well", () => {
	assert.equal(say("∃(x ∈ S), f(x) = x", "ℕ", "S"), "∃(x ∈ ℕ), S(x) = x");
});

test("functions put their argument where their notation says", () => {
	assert.equal(say("f(f(a)) = a", "ℝ", "sin"), "sin(sin(a)) = a");
	assert.equal(say("f(f(a)) = a", "ℤ", "−…"), "−(−a) = a");
	assert.equal(say("f(f(a)) = f(a)", "ℕ", "…!"), "(a!)! = a!");
	assert.equal(say("f(f(a)) = f(a)", "ℤ", "|…|"), "||a|| = |a|");
	assert.equal(say("∃(n ∈ ℕ), fⁿ(a) = f(a)", "ℤ", "−…"), "∃(n ∈ ℕ), (−…)ⁿ(a) = −a");
});

test("with the signs that the pages give", () => {
	const page = (definition: string, operation: string) => formulate(definition, "ℝ", [operation], KINDS.unary.signs).map((part) => part.text).join("");
	assert.equal(page("f(f(a)) = f(a)", "|…|"), "||a|| = |a|");
	assert.equal(page("f(a + b) = f(a) + f(b)", "⌊…⌋"), "⌊a + b⌋ = ⌊a⌋ + ⌊b⌋");
	assert.equal(page("f(a + b) = f(a) + f(b)", "sin"), "sin(a + b) = sin(a) + sin(b)");
	assert.equal(page("a = b ⇒ f(a) = f(b)", "…!"), "a = b ⇒ a! = b!");
});

test("parentheses only where they are needed", () => {
	assert.equal(say("f(a + b) = f(a) + f(b)", "ℝ", "−…"), "−(a + b) = −a + (−b)");
	assert.equal(say("f(a × b) = f(a) × f(b)", "ℝ", "…⁻¹"), "(a × b)⁻¹ = a⁻¹ × b⁻¹");
	assert.equal(say("f(−a) = −f(a)", "ℝ", "−…"), "−(−a) = −(−a)");
	assert.equal(say("f(−a) = −f(a)", "ℝ", "…!"), "(−a)! = −a!");
	assert.equal(say("f(−a) = f(a)", "ℝ", "²√…"), "²√(−a) = ²√a");
	assert.equal(say("f(f(a)) = f(a)", "ℝ", "2…²−1"), "2(2a²−1)²−1 = 2a²−1");
	assert.equal(say("f(a + b) = f(a)", "ℝ", "2^{…}"), "2^{a + b} = 2^{a}");
});

test("an order, only when there is one", () => {
	const text = "a ≤ b ⇒ c ○ a ≤ c ○ b";
	assert.equal(formulate(text, "ℕ", ["×", "∣"], ["○", "≤"]).map((part) => part.text).join(""), "a ∣ b ⇒ c × a ∣ c × b");
	assert.equal(say("a ≤ b ⇒ f(a) ≤ f(b)", "ℝ", "sin"), "a ≤ b ⇒ sin(a) ≤ sin(b)");
});

test("pairs of operations", () => {
	assert.equal(say("a ⊗ (b ⊕ c) = (a ⊗ b) ⊕ (a ⊗ c)", "ℤ", "+", "×"), "a × (b + c) = (a × b) + (a × c)");
	assert.equal(say("(S,⊕) commutative group", "ℤ", "+", "×"), "(ℤ,+) commutative group");
});
