import { partOf, type Kind, type Status } from "./model.ts";

// What a rule says, and which algebras have something to say about it.

/** "2.!commutative" is about the second operation; `positions` is empty when it is about all of them. */
export interface Literal {
	text: string;
	positions: number[];
	slug: string;
	/** Whether the property must hold, or fail. */
	holds: boolean;
}
export interface Statement {
	premises: Literal[];
	conclusion: Literal;
	/** For a definition, whether it needs all of the premises, or any one of them. */
	any: boolean;
}

function literal(text: string): Literal {
	const [, not, numbers, slug] = /^\s*([!¬]?)\s*(?:([123]+)\.)?([a-z0-9-]+)\s*$/.exec(text)!;
	return { text: text.trim(), positions: [...numbers ?? ""].map((n) => Number(n) - 1), slug, holds: !not };
}

/** "a & !b => c", "c = a ∧ ¬b", or "c = a ∨ b". */
export function read(text: string): Statement {
	const [left, right] = text.split(/ => | = /);
	const [conclusion, premises] = text.includes(" => ") ? [right, left] : [left, right];
	return { premises: premises === "always" ? [] : premises.split(/ [&∧∨] /).map(literal), conclusion: literal(conclusion), any: premises.includes(" ∨ ") };
}

export interface Candidate {
	slug: string;
	symbol: string;
	/** Slugs of its operations. */
	operations: string;
	/** Whether the properties of 𝔽ₚ, for instance, are about all p. */
	parameters: string | null;
}

/** The algebra that a literal is about: (ℤ, ×), for "2.monoid" and (ℤ, +, ×). */
function subject(kind: Kind, { positions }: Literal, a: Candidate): string {
	if (!positions.length) return a.slug;
	const operations = a.operations.split(" ");
	return `${partOf(kind, positions).kind}/${a.slug.split("/")[1]}/${positions.map((i) => operations[i]).join("-")}`;
}

export class Evaluation {
	private known = new Map<string, Status>();
	private kind: Kind;
	private statement: Statement;
	private algebras: Candidate[];
	private total: boolean;
	constructor(kind: Kind, statement: Statement, algebras: Candidate[], facts: { algebra: string; property: string; status: Status }[], total: boolean) {
		this.kind = kind;
		this.statement = statement;
		this.algebras = algebras;
		this.total = total;
		for (const { algebra, property, status } of facts) this.known.set(`${algebra} ${property}`, status);
	}
	/** Whether what a literal says is true of an algebra, if that is known. */
	private is(x: Literal, a: Candidate): boolean | undefined {
		const status = this.known.get(`${subject(this.kind, x, a)} ${x.slug}`);
		return status === "holds" ? x.holds : status === "fails" || status === "nearly" ? !x.holds : undefined;
	}
	/** The theorems are about operations that are defined everywhere. */
	private applies(a: Candidate): boolean {
		const structure = a.slug.split("/")[1];
		return !this.total || a.operations.split(" ").every((operation, i) => {
			const { kind } = partOf(this.kind, [i]);
			return kind === "endorelation" || this.known.get(`${kind}/${structure}/${operation} closed`) === "holds";
		});
	}
	private where(test: (a: Candidate) => { true: Literal[]; false: Literal[] }): Candidate[] {
		return this.algebras.filter((a) => {
			const wanted = test(a);
			// "fails" about 𝔽ₚ says that it does for some p: two of these may be about different ones
			const failures = [...wanted.true.filter((x) => !x.holds), ...wanted.false.filter((x) => x.holds)];
			return this.applies(a) && (!a.parameters || failures.length <= 1)
				&& wanted.true.every((x) => this.is(x, a) === true) && wanted.false.every((x) => this.is(x, a) === false);
		});
	}
	/** All that is asked for holds. */
	examples = () => this.statement.any
		? this.where(() => ({ true: [this.statement.conclusion], false: [] }))
		: this.where(() => ({ true: [...this.statement.premises, this.statement.conclusion], false: [] }));
	/** All but one of the conditions hold, and the conclusion does not. */
	without(premise: Literal): Candidate[] {
		const { premises, conclusion } = this.statement;
		return this.where(() => ({ true: premises.filter((x) => x !== premise), false: [premise, conclusion] }));
	}
	/** The conclusion holds without one of the conditions. */
	converse(): Candidate[] {
		const { premises, conclusion } = this.statement;
		const found = new Set(premises.flatMap((premise) => this.where(() => ({ true: [conclusion], false: [premise] }))));
		return this.algebras.filter((a) => found.has(a));
	}
}
