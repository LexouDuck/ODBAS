import assert from "node:assert/strict";
import { test } from "node:test";
import { formulate } from "./formulation.ts";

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

test("an order, only when there is one", () => {
	const text = "a ≤ b ⇒ c ○ a ≤ c ○ b";
	assert.equal(formulate(text, "ℕ", ["×", "∣"], ["○", "≤"]).map((part) => part.text).join(""), "a ∣ b ⇒ c × a ∣ c × b");
	assert.equal(say("a ≤ b ⇒ f(a) ≤ f(b)", "ℝ", "sin"), "a ≤ b ⇒ sin(a) ≤ sin(b)");
});

test("pairs of operations", () => {
	assert.equal(say("a ⊗ (b ⊕ c) = (a ⊗ b) ⊕ (a ⊗ c)", "ℤ", "+", "×"), "a × (b + c) = (a × b) + (a × c)");
	assert.equal(say("(S,⊕) commutative group", "ℤ", "+", "×"), "(ℤ,+) commutative group");
});
