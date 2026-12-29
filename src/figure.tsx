import type { Kind } from "./model";
import { Sym } from "./ui";
import { plain } from "./notation";

// What an operation looks like: its table of results, its arrows, or its curve.

/** `values` are the results for (T,T), (T,F), (F,T), (F,F), or for T and F. */
export function TruthTable({ values, symbol }: { values: string; symbol: string }) {
	const letters = values.length === 2 ? ["a"] : ["a", "b"];
	const say = letters.length === 2 ? `a ${symbol} b` : symbol.includes("…") ? symbol.replace("…", "a") : `${symbol}(a)`;
	return (
		<table className="truth">
			<thead><tr>{letters.map((x) => <th key={x} scope="col"><Sym>{x}</Sym></th>)}<th scope="col"><Sym>{say}</Sym></th></tr></thead>
			<tbody>
				{[...values].map((value, i) => (
					<tr key={i}>
						{letters.map((x, j) => <td key={x}>{i >> (letters.length - 1 - j) & 1 ? "F" : "T"}</td>)}
						<td className={value === "T" ? "true" : "false"}>{value}</td>
					</tr>
				))}
			</tbody>
		</table>
	);
}

/** The results of an operation on a few elements, as a line for each a, with a word for each b. */
export function CayleyTable({ rows, elements, symbol }: { rows: string; elements: string; symbol: string }) {
	const names = elements.split(" ");
	return (
		<table className="cayley">
			<thead><tr><th scope="col"><Sym>a {symbol} b</Sym></th>{names.map((b) => <th key={b} scope="col">{b}</th>)}</tr></thead>
			<tbody>
				{rows.split("\n").map((row, i) => (
					<tr key={names[i]}>
						<th scope="row">{names[i]}</th>
						{row.split(" ").map((value, j) => <td key={names[j]}>{value}</td>)}
					</tr>
				))}
			</tbody>
		</table>
	);
}

/** A relation on a few elements: an arrow goes from a to b when they are related. */
export function Graph({ rows, elements, name }: { rows: string; elements: string; name: string }) {
	const names = elements.split(" "), related = rows.split("\n").map((row) => row.split(" ").map((value) => value === "T"));
	const place = names.map((_, i) => {
		const angle = 2 * Math.PI * i / names.length - Math.PI / 2;
		return { x: 120 * Math.cos(angle), y: 105 * Math.sin(angle) };
	});
	return (
		<svg className="graph" viewBox="-170 -130 340 250" role="img" aria-label={`Arrows between the related elements: ${plain(name)}`}>
			<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto"><path d="M0 0L10 5L0 10z" /></marker></defs>
			{related.flatMap((row, i) => row.map((is, j) => {
				if (!is || i === j) return null;
				// from the edge of one name to the edge of the other
				const [p, q] = [place[i], place[j]], dx = q.x - p.x, dy = q.y - p.y;
				const gap = 1 / Math.hypot(dx / 38, dy / 17);
				return <line key={`${i} ${j}`} x1={p.x + dx * gap} y1={p.y + dy * gap} x2={q.x - dx * gap} y2={q.y - dy * gap} markerEnd="url(#arrow)" />;
			}))}
			{names.map((element, i) => <text key={element} x={place[i].x} y={place[i].y} textAnchor="middle" dominantBaseline="central">{element}</text>)}
		</svg>
	);
}

/** ∫ from 0 to x of the bell curve, by Simpson's rule. */
function erf(x: number): number {
	const steps = 40, h = x / steps, bell = (t: number) => Math.exp(-t * t);
	let sum = bell(0) + bell(x);
	for (let i = 1; i < steps; i++) sum += (i % 2 ? 4 : 2) * bell(i * h);
	return sum * h / 3 * 2 / Math.sqrt(Math.PI);
}

/** Lanczos approximation. */
function gamma(x: number): number {
	if (x < 0.5) return Math.PI / (Math.sin(Math.PI * x) * gamma(1 - x));
	const c = [676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
	const t = x + 6.5, sum = c.reduce((s, value, i) => s + value / (x + i), 0.99999999999980993);
	return Math.sqrt(2 * Math.PI) * t ** (x - 0.5) * Math.exp(-t) * sum;
}

// by the slug of the operation, in data/operations.toml
const CURVES: Record<string, (x: number) => number> = {
	pos: (x) => x,
	neg: (x) => -x,
	succ: (x) => x + 1,
	abs: Math.abs,
	sign: Math.sign,
	inv: (x) => 1 / x,
	factorial: (n) => gamma(n + 1),
	gamma,
	sqrt: Math.sqrt,
	cbrt: Math.cbrt,
	exp: Math.exp,
	ln: Math.log,
	erf,
	floor: Math.floor,
	ceil: Math.ceil,
	round: Math.round,
	trunc: Math.trunc,
	frac: (x) => x - Math.floor(x),
	sin: Math.sin,
	cos: Math.cos,
	tan: Math.tan,
	cot: (x) => 1 / Math.tan(x),
	sec: (x) => 1 / Math.cos(x),
	csc: (x) => 1 / Math.sin(x),
	arcsin: Math.asin,
	arccos: Math.acos,
	arctan: Math.atan,
	arccot: (x) => Math.PI / 2 - Math.atan(x),
	arcsec: (x) => Math.acos(1 / x),
	arccsc: (x) => Math.asin(1 / x),
};
const WIDTH = 6.5, HEIGHT = 4.5, UNIT = 32;
const at = (x: number, y: number) => `${(x * UNIT).toFixed(1)} ${(-y * UNIT).toFixed(1)}`;

/** Goes from x0 to x1 in small steps, smaller still where the curve is steep. A gap that stays
 *  as wide however small the step is a jump, so the pen is lifted. */
function path(f: (x: number) => number): string {
	const parts: string[] = [], visible = (y: number) => Math.abs(y) <= HEIGHT * 1.5;
	const draw = (x0: number, y0: number, x1: number, y1: number, depth: number) => {
		if (!visible(y0) && !visible(y1) && Math.sign(y0) === Math.sign(y1)) return;
		if (Math.abs(y1 - y0) < 0.1 && visible(y0) && visible(y1)) {
			parts.push(`M${at(x0, y0)}L${at(x1, y1)}`);
		} else if (depth > 0) {
			const middle = (x0 + x1) / 2, y = f(middle);
			draw(x0, y0, middle, y, depth - 1);
			draw(middle, y, x1, y1, depth - 1);
		}
	};
	const step = 1 / 16, hair = 1e-7; // off the grid, where many of these functions jump or have no value
	for (let x = -WIDTH - hair; x < WIDTH; x += step) draw(x, f(x), x + step, f(x + step), 14);
	return parts.join("").replace(/L([^ML]+)(?:M\1)(?=L)/g, "L$1"); // joins the pieces into lines
}

/** The curve of a function on numbers, or its points on ℕ and ℤ. Nothing for other functions. */
export function Curve({ kind, structure, operation, name }: { kind: Kind; structure: string; operation: string; name: string }) {
	const f = CURVES[operation], whole = structure === "nat" || structure === "int";
	if (kind !== "unary" || !f || !(whole || structure === "rat" || structure === "real")) return null;
	const points: [number, number][] = [];
	for (let x = structure === "nat" ? 0 : -6; whole && x <= 6; x++) {
		const y = f(x), nearest = Math.round(y);
		if (Math.abs(y - nearest) < 1e-6 && Math.abs(y) <= HEIGHT && (structure === "int" || nearest >= 0)) points.push([x, nearest]);
	}
	const ticks = Array.from({ length: 13 }, (_, i) => i - 6).filter(Boolean);
	return (
		<svg className="curve" viewBox={`${-WIDTH * UNIT} ${-HEIGHT * UNIT} ${2 * WIDTH * UNIT} ${2 * HEIGHT * UNIT}`} role="img" aria-label={`Curve: ${plain(name)}`}>
			<path className="axes" d={`M${at(-WIDTH, 0)}H${WIDTH * UNIT}M${at(0, -HEIGHT)}V${-HEIGHT * UNIT}`
				+ ticks.map((i) => `M${at(i, -0.08)}V${0.08 * -UNIT}${Math.abs(i) < HEIGHT ? `M${at(-0.08, i)}H${0.08 * UNIT}` : ""}`).join("")} />
			<text x={UNIT} y={UNIT * 0.6} textAnchor="middle">1</text>
			<text x={-UNIT * 0.3} y={-UNIT + 5} textAnchor="middle">1</text>
			{whole ? points.map(([x, y]) => <circle key={x} cx={x * UNIT} cy={-y * UNIT} r="4" />) : <path className="line" d={path(f)} />}
		</svg>
	);
}
