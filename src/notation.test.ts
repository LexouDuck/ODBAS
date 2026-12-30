import assert from "node:assert/strict";
import { test } from "node:test";
import { parse, plain, type Part } from "./notation.ts";

const html = (parts: Part[]): string =>
	parts.map((p) => typeof p === "string" ? p : `<${p.shift}>${html(p.parts)}</${p.shift}>`).join("");
const show = (text: string) => html(parse(text));

test("characters of Unicode and written-out ones look the same", () => {
	assert.equal(show("𝔽ₚ, 𝔽_q"), "𝔽<sub>p</sub>, 𝔽<sub>q</sub>");
	assert.equal(show("ℝ^{m×n}"), "ℝ<sup>m×n</sup>");
	assert.equal(show("a⁻¹ ○ aⁿ"), "a<sup>−1</sup> ○ a<sup>n</sup>");
	assert.equal(show("D₂ₙ = Σ₁*"), "D<sub>2n</sub> = Σ<sub>1</sub>*");
	assert.equal(show("lim_{x→±∞} f(x)"), "lim<sub>x→±∞</sub> f(x)");
});

test("an index inside of an exponent", () => {
	assert.equal(show("2^{ℵ₀}"), "2<sup>ℵ<sub>0</sub></sup>");
});

test("not everything with an underscore is an index", () => {
	assert.equal(show("snake_case"), "snake_case");
	assert.equal(show("{a, b}"), "{a, b}");
});

test("without markup", () => {
	assert.equal(plain("𝔽ₚ, 𝔽_q, a⁻¹"), "𝔽ₚ, 𝔽_q, a⁻¹");
	assert.equal(plain("ℝ^{m×n}"), "ℝ^(m×n)");
	assert.equal(plain("2^{ℵ₀}"), "2^(ℵ₀)");
});
