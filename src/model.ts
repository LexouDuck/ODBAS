// The rows the pages work with. The tables behind them are described in tools/schema.sql.

export type Kind = "binary" | "endorelation" | "unary" | "pair" | "nary";
export type Status = "holds" | "fails" | "partial" | "unknown" | "not-applicable";
export type Evidence = "proved" | "derived" | "claimed" | "inferred";
export type Language = "math" | "lean" | "rocq" | "agda";

// in the order of the tabs
export const KINDS: Record<Kind, { name: string; plural: string; shape: string }> = {
	unary: { name: "function", plural: "Functions", shape: "S → S" },
	binary: { name: "binary operation", plural: "Binary operations", shape: "S × S → S" },
	nary: { name: "n-ary operation", plural: "N-ary operations", shape: "Sⁿ → S" },
	pair: { name: "pair of operations", plural: "Pairs of operations", shape: "two of S × S → S" },
	endorelation: { name: "relation", plural: "Relations", shape: "⊆ S × S" },
};

export const STATUS: Record<Status, string> = {
	holds: "holds",
	fails: "fails",
	partial: "fails in general",
	unknown: "unknown",
	"not-applicable": "does not apply",
};

export const EVIDENCE: Record<Evidence, { name: string; meaning: string }> = {
	proved: { name: "proved", meaning: "A proof assistant has checked a proof of it." },
	derived: { name: "derived", meaning: "It follows from proved facts." },
	claimed: { name: "claimed", meaning: "Written in the tables by hand; no checked proof yet." },
	inferred: { name: "inferred", meaning: "It would follow from claims that have no checked proof yet." },
};

export const LANGUAGE: Record<Language, string> = { math: "On paper", lean: "Lean", rocq: "Rocq", agda: "Agda" };

export interface Algebra { id: number; slug: string; symbol: string; kind: Kind }
export interface Property { id: number; slug: string; name: string; kind: Kind; aliases?: string | null }
/** The other names of property p, in a query. */
export const ALIASES = "(SELECT group_concat(value, ', ') FROM alias WHERE property_id = p.id AND type = 'name') AS aliases";
export interface Assertion { status: Status; evidence: Evidence; detail: string | null }

export const REPOSITORY = "https://github.com/LexouDuck/ODBAS";
export const sourceUrl = (path: string, line?: number | null, end?: number | null) =>
	`${REPOSITORY}/blob/master/${path.split("/").map(encodeURIComponent).join("/")}${line ? `#L${line}${end && end > line ? `-L${end}` : ""}` : ""}`;
export const wikipediaUrl = (title: string) => `https://en.wikipedia.org/wiki/${encodeURIComponent(title.replaceAll(" ", "_"))}`;
