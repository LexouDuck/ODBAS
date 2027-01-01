// Indices and exponents, in text that has to be read outside of a web page too: in data/, in the
// tables, in the database, in tooltips. Those that Unicode has are written with it: "𝔽ₚ", "a⁻¹".
// It lacks many, such as an index q or an exponent ×. The others are written as in LaTeX: "𝔽_q",
// "ℝ^{m×n}". A page shows all of them the same way, with <sub> and <sup>.

export interface Shift {
	shift: "sub" | "sup";
	parts: Part[];
}
export type Part = string | Shift;

const SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ";
const SUB = "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ";
const base = (text: string) => text.normalize("NFKC"); // "⁻¹" → "−1"
const raised = new Map([...SUP].map((c) => [`^${base(c)}`, c]));
const lowered = new Map([...SUB].map((c) => [`_${base(c)}`, c]));

const PLACE = new RegExp(`[_^]\\{|_[\\p{L}∞](?!\\p{L})|[${SUP}]+|[${SUB}]+`, "u");

/** Splits "ℝ^{m×n}" into "ℝ" and an exponent made of "m×n". */
export function parse(text: string): Part[] {
	const parts: Part[] = [];
	for (let match; (match = PLACE.exec(text));) {
		const [found] = match;
		let end = match.index + found.length;
		let inside: Part[];
		if (found.endsWith("{")) {
			const close = closing(text, end - 1);
			inside = parse(text.slice(end, close));
			end = close + 1;
		} else {
			inside = [base(found[0] === "_" ? found.slice(1) : found)];
		}
		if (match.index) parts.push(text.slice(0, match.index));
		parts.push({ shift: found[0] === "_" || SUB.includes(found[0]) ? "sub" : "sup", parts: inside });
		text = text.slice(end);
	}
	if (text) parts.push(text);
	return parts;
}

/** The same without markup, for a tooltip: "ℝ^(m×n)". */
export function plain(text: string): string {
	return parse(text).map((part) => {
		if (typeof part === "string") return part;
		const sign = part.shift === "sup" ? "^" : "_";
		const inside = part.parts.map((p) => typeof p === "string" ? p : plain(write(p))).join("");
		const characters = [...inside].map((c) => (part.shift === "sup" ? raised : lowered).get(sign + c));
		if (characters.every(Boolean)) return characters.join("");
		return sign + ([...inside].length === 1 ? inside : `(${inside})`);
	}).join("");
}

const write = ({ shift, parts }: Shift): string =>
	`${shift === "sup" ? "^" : "_"}{${parts.map((p) => typeof p === "string" ? p : write(p)).join("")}}`;

/** The position of the brace that closes the one at `start`. */
function closing(text: string, start: number): number {
	let depth = 0;
	for (let i = start; i < text.length; i++) {
		if (text[i] === "{") depth++;
		if (text[i] === "}" && --depth === 0) return i;
	}
	return text.length;
}
