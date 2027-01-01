import { useId, type ReactNode } from "react";
import type { Kind } from "../model";
import { plain } from "../notation";

// What operations on sets, and relations between them, look like (Venn and Euler diagrams).

/** Which parts are in the result: only in a, in both, only in b, in neither. */
type Parts = { a?: boolean; both?: boolean; b?: boolean; neither?: boolean };

// by the slug of the operation, in data/operations.toml
const OPERATIONS: Record<string, Parts> = {
	"binary/inter": { both: true },
	"binary/union": { a: true, both: true, b: true },
	"binary/diff": { a: true },
	"binary/symm-diff": { a: true, b: true },
	"unary/compl": { neither: true },
};

const A = { cx: 122, cy: 90, r: 60 }, B = { cx: 198, cy: 90, r: 60 };

/** Two sets that overlap, with the result of an operation in color; a single set, for a complement. */
function Overlap({ parts, one, within, name }: { parts: Parts; one: boolean; within?: string; name: string }) {
	const id = useId();
	const a = one ? { ...A, cx: 160 } : A;
	const everything = <rect x="8" y="8" width="304" height="164" rx="3" />;
	// white is what stays; black is what is cut out
	const without = (key: string, holes: ReactNode) => <mask id={`${id}${key}`}><g fill="#fff">{everything}</g><g fill="#000">{holes}</g></mask>;
	return (
		<svg className="venn" viewBox="0 0 320 180" role="img" aria-label={name}>
			{without("a", !one && <circle {...B} />)}
			{without("b", <circle {...a} />)}
			{without("neither", <><circle {...a} />{!one && <circle {...B} />}</>)}
			<clipPath id={`${id}both`}><circle {...B} /></clipPath>
			<g className="region">
				{parts.neither && <g mask={`url(#${id}neither)`}>{everything}</g>}
				{parts.a && <circle {...a} mask={`url(#${id}a)`} />}
				{parts.b && <circle {...B} mask={`url(#${id}b)`} />}
				{parts.both && <circle {...a} clipPath={`url(#${id}both)`} />}
			</g>
			<g className="edge">
				{within && everything}
				<circle {...a} />
				{!one && <circle {...B} />}
			</g>
			{within && <text x="20" y="28">{within}</text>}
			<text x={a.cx - (one ? 0 : 74)} y={one ? 95 : 48} textAnchor="middle">a</text>
			{!one && <text x={B.cx + 74} y="48" textAnchor="middle">b</text>}
		</svg>
	);
}

/** ⊔: what is in both sets counts twice, so that they do not overlap in the result. */
function Apart({ name }: { name: string }) {
	const a = { ...A, cx: 88 }, b = { ...B, cx: 232 };
	return (
		<svg className="venn" viewBox="0 0 320 180" role="img" aria-label={name}>
			<g className="region"><circle {...a} /><circle {...b} /></g>
			<g className="edge"><circle {...a} /><circle {...b} /></g>
			<text x={a.cx} y="95" textAnchor="middle">a</text>
			<text x={b.cx} y="95" textAnchor="middle">b</text>
		</svg>
	);
}

/** ×: one point for each pair. */
function Product({ name }: { name: string }) {
	const columns = [0, 1, 2, 3, 4], rows = [0, 1, 2];
	const x = (i: number) => 110 + i * 38, y = (j: number) => 112 - j * 38;
	return (
		<svg className="venn" viewBox="0 0 320 180" role="img" aria-label={name}>
			<rect className="region" x="88" y="14" width="196" height="120" rx="3" />
			<g className="edge">
				<rect x="88" y="144" width="196" height="26" rx="13" />
				<rect x="52" y="14" width="26" height="120" rx="13" />
			</g>
			<g className="points">
				{columns.map((i) => <circle key={i} cx={x(i)} cy="157" r="3.5" />)}
				{rows.map((j) => <circle key={j} cx="65" cy={y(j)} r="3.5" />)}
			</g>
			<g className="points results">{columns.flatMap((i) => rows.map((j) => <circle key={`${i} ${j}`} cx={x(i)} cy={y(j)} r="4.5" />))}</g>
			<text x="298" y="162">a</text>
			<text x="36" y="28">b</text>
		</svg>
	);
}

/** The ways that two sets can be with regard to each other. Being empty is left out. */
const POSITIONS = [
	{ name: "a is a part of b",               a: { cx: 40, cy: 44, r: 16 }, b: { cx: 48, cy: 44, r: 34 }, labels: [[40, 49], [68, 34]] },
	{ name: "a and b are the same",           a: { cx: 48, cy: 44, r: 30 }, b: { cx: 48, cy: 44, r: 34 }, labels: [[40, 49], [56, 49]] },
	{ name: "b is a part of a",               a: { cx: 48, cy: 44, r: 34 }, b: { cx: 40, cy: 44, r: 16 }, labels: [[68, 34], [40, 49]] },
	{ name: "a and b overlap",                a: { cx: 36, cy: 44, r: 26 }, b: { cx: 62, cy: 44, r: 26 }, labels: [[24, 49], [74, 49]] },
	{ name: "a and b have nothing in common", a: { cx: 24, cy: 44, r: 21 }, b: { cx: 72, cy: 44, r: 21 }, labels: [[24, 49], [72, 49]] },
];
const RELATIONS: Record<string, boolean[]> = {
	"ssubset": [true, false, false, false, false],
	"subset": [true, true, false, false, false],
	"ssuperset": [false, false, true, false, false],
	"superset": [false, true, true, false, false],
};

function Positions({ related, symbol }: { related: boolean[]; symbol: string }) {
	return (
		<ul className="positions">
			{POSITIONS.map(({ name, a, b, labels }, i) => (
				<li key={name} className={related[i] ? "" : "not"}>
					<svg viewBox="0 0 96 88" role="img" aria-label={name}>
						{related[i] && <g className="region"><circle {...a} /></g>}
						<g className="edge"><circle {...a} /><circle {...b} /></g>
						{labels.map(([x, y], j) => <text key={j} x={x} y={y} textAnchor="middle">{"ab"[j]}</text>)}
					</svg>
					<span className="math">{related[i] ? `a ${symbol} b` : "no"}</span>
				</li>
			))}
		</ul>
	);
}

/** Of nothing else than sets, their subsets, and tables, which are sets of rows. */
export function Venn({ kind, structure, operations }: { kind: Kind; structure: string; operations: { slug: string; kind: string; symbol: string; name: string }[] }) {
	if (!["set", "powerset", "relation"].includes(structure)) return null;
	const [first] = operations;
	if (kind === "endorelation") {
		const related = RELATIONS[first.slug.replace("not-", "")];
		if (!related) return null;
		return <Positions related={first.slug.startsWith("not-") ? related.map((x) => !x) : related} symbol={first.symbol} />;
	}
	const pictures = operations.map(({ slug, kind, symbol, name }) => {
		const say = plain(`${name}: ${kind === "unary" ? symbol.replace("…", "a") : `a ${symbol} b`}`);
		const parts = OPERATIONS[`${kind}/${slug}`];
		const picture = parts ? <Overlap parts={parts} one={kind === "unary"} within={structure === "powerset" ? "X" : undefined} name={say} />
			: structure !== "set" ? null : slug === "disjoint-union" ? <Apart name={say} /> : slug === "cartesian" ? <Product name={say} /> : null;
		return picture && <figure key={slug}>{picture}{operations.length > 1 && <figcaption className="math">a {symbol} b</figcaption>}</figure>;
	});
	return pictures.some(Boolean) ? <div className="venns">{pictures}</div> : null;
}
