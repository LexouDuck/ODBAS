// The rows the pages work with. The tables behind them are described in tools/schema.sql.

export type Kind = "binary" | "endorelation" | "unary" | "pair" | "nary" | "operation-order" | "pair-order";
export type Status = "holds" | "fails" | "partial" | "unknown" | "not-applicable";
export type Evidence = "proved" | "derived" | "claimed" | "inferred";
export type Language = "math" | "lean" | "rocq" | "agda";

// In the order of the tabs. `signs` stand for the operations in the definitions of properties,
// and `parts` are their kinds, as in tools/catalogue.py.
export const KINDS: Record<Kind, { name: string; plural: string; shape: string; signs: string[]; parts: Kind[] }> = {
	endorelation:      { name: "relation",                         plural: "Relations",             shape: "⊆ S × S",      signs: ["○"],           parts: ["endorelation"] },
	unary:             { name: "function",                         plural: "Functions",             shape: "S → S",        signs: ["f"],           parts: ["unary"] },
	binary:            { name: "binary operation",                 plural: "Binary operations",     shape: "S × S → S",    signs: ["○"],           parts: ["binary"] },
	nary:              { name: "n-ary operation",                  plural: "N-ary operations",      shape: "Sⁿ → S",       signs: ["○"],           parts: ["nary"] },
	pair:              { name: "pair of operations",               plural: "Pairs of operations",   shape: "(S, ⊕, ⊗)",    signs: ["⊕", "⊗"],      parts: ["binary", "binary"] },
	"operation-order": { name: "operation with an order",          plural: "Operations and orders", shape: "(S, ○, ≤)",    signs: ["○", "≤"],      parts: ["binary", "endorelation"] },
	"pair-order":      { name: "pair of operations with an order", plural: "Pairs and orders",      shape: "(S, ⊕, ⊗, ≤)", signs: ["⊕", "⊗", "≤"], parts: ["binary", "binary", "endorelation"] },
};

/** The first tab, which is shown when an address does not name one. */
export const FIRST = Object.keys(KINDS)[0] as Kind;

/** What a property says of some of the operations: those at `positions`, from 0. */
export function partOf(kind: Kind, positions: number[]): { kind: Kind; signs: string } {
	const parts = positions.map((i) => KINDS[kind].parts[i]).join();
	const found = (Object.keys(KINDS) as Kind[]).find((k) => KINDS[k].parts.join() === parts);
	return { kind: found ?? kind, signs: positions.map((i) => KINDS[kind].signs[i]).join(",") };
}

export const STATUS: Record<Status, string> = {
	holds: "holds",
	fails: "fails",
	partial: "fails in general",
	unknown: "unknown",
	"not-applicable": "does not apply",
};

export const EVIDENCE: Record<Evidence, { name: string; meaning: string }> = {
	proved:   { name: "proved",   meaning: "A proof assistant has checked a proof of it." },
	derived:  { name: "derived",  meaning: "It follows from proved facts." },
	claimed:  { name: "claimed",  meaning: "Written in the tables by hand; no checked proof yet." },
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
	`${path.startsWith("https://") ? path : `${REPOSITORY}/blob/master/${path.split("/").map(encodeURIComponent).join("/")}`}${line ? `#L${line}${end && end > line ? `-L${end}` : ""}` : ""}`;
export const wikipediaUrl = (title: string) => `https://en.wikipedia.org/wiki/${encodeURIComponent(title.replaceAll(" ", "_"))}`;
