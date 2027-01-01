// Property definitions are written for any algebra: "a ○ b = b ○ a" on a set S, "f(f(a)) = a"
// for a function, "⊕" and "⊗" for a pair of operations, "≤" for an order that comes with them.
// This says them about one algebra.

/** `own` marks what was filled in, so that the page can tell the ⇒ of (𝔹, ⇒) from "implies". */
export interface Part {
	text: string;
	own: boolean;
}

export function formulate(definition: string, structure: string, operations: string[], signs = operations.length === 2 ? ["⊕", "⊗"] : ["○"]): Part[] {
	const parts: Part[] = [];
	const add = (text: string, own: boolean) => {
		const last = parts.at(-1);
		if (last?.own === own) last.text += text;
		else if (text) parts.push({ text, own });
	};
	const [first] = operations;
	// f(f(a)) nests, so the argument of f is formulated by a call of its own
	const walk = (text: string) => {
		for (let i = 0; i < text.length;) {
			const rest = text.slice(i);
			const sign = rest[0] === "f" ? -1 : signs.indexOf(rest[0]); // f is handled below
			if (sign >= 0) { add(operations[sign], true); i++; }
			else if (rest[0] === "S" && isAlone(text, i)) { add(structure, true); i++; }
			else if (rest[0] === "f" && isAlone(text, i)) {
				const argument = rest[1] === "(" ? rest.slice(2, closing(rest, 1)) : undefined;
				if (argument === undefined) {
					// "fⁿ(a)", "f'(x)", "f ∈ C(S,S)": the function itself
					add(first.includes("…") && /^f[ⁿ']/.test(rest) ? `(${first})` : first, true);
					i++;
				} else {
					apply(argument);
					i += argument.length + 3;
				}
			} else { add(rest[0], false); i++; }
		}
	};
	const apply = (argument: string) => {
		// "sgn" is applied as sgn(a); "−…", "…!" and "|…|" show where the argument goes
		const [before, after] = first.includes("…") ? first.split("…") : [`${first}(`, ")"];
		const enclosed = /[(|⌊⌈{]$/.test(before) && /^[)|⌋⌉}]/.test(after); // |a + b|, but 2(a + b)² − 1
		const inner = !enclosed && !/^[\p{L}\p{N}′']+$/u.test(argument); // −(a + b), (−a)!
		const outer = /^[+−]$/.test(before) && /[+−×·]\s*$/.test(parts.at(-1)?.text ?? ""); // −a + (−b)
		if (outer) add("(", false);
		add(before, true);
		if (inner) add("(", false);
		walk(argument);
		if (inner) add(")", false);
		add(after, true);
		if (outer) add(")", false);
	};
	walk(definition);
	return parts;
}

/** A name of its own: the S of "∈ S", not the S of "Set". */
function isAlone(text: string, index: number): boolean {
	const letter = /[\p{L}\p{N}_]/u;
	// ⁿ counts as a letter for Unicode, but Sⁿ and fⁿ are about S and f
	const next = text[index + 1] ?? "";
	return !letter.test(text[index - 1] ?? "") && (next === "ⁿ" || !letter.test(next));
}

/** The position of the parenthesis that closes the one at `start`. */
function closing(text: string, start: number): number {
	let depth = 0;
	for (let i = start; i < text.length; i++) {
		if (text[i] === "(") depth++;
		if (text[i] === ")" && --depth === 0) return i;
	}
	return text.length;
}
