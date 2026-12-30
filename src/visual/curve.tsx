import type { Kind } from "../model";
import { plain } from "../notation";
import { HEIGHT, Plane, WIDTH, type Seen, type View } from "./plane";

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
	id: (x) => x,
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
	round: (x) => Math.sign(x) * Math.round(Math.abs(x)),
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

/** The curve on the picture, going from left to right in small steps, smaller still where it is
 *  steep. A gap that stays as wide however small the step is a jump, so the pen is lifted. */
function path(f: (x: number) => number, view: View): string {
	const parts: string[] = [], visible = (y: number) => y >= -HEIGHT && y <= 2 * HEIGHT;
	const at = (px: number) => HEIGHT / 2 - (f(view.x + (px - WIDTH / 2) / view.unit) - view.y) * view.unit;
	const draw = (x0: number, y0: number, x1: number, y1: number, depth: number) => {
		if (!visible(y0) && !visible(y1) && Math.sign(y0) === Math.sign(y1)) return;
		if (Math.abs(y1 - y0) < 3 && visible(y0) && visible(y1)) {
			parts.push(`M${x0.toFixed(2)} ${y0.toFixed(2)}L${x1.toFixed(2)} ${y1.toFixed(2)}`);
		} else if (depth > 0) {
			const middle = (x0 + x1) / 2, y = at(middle);
			draw(x0, y0, middle, y, depth - 1);
			draw(middle, y, x1, y1, depth - 1);
		}
	};
	const step = 2, hair = 1e-5; // off the grid, where many of these functions jump or have no value
	for (let x = -hair; x < WIDTH; x += step) draw(x, at(x), x + step, at(x + step), 13);
	return parts.join("").replace(/L([^ML]+)(?:M\1)(?=L)/g, "L$1"); // joins the pieces into lines
}

/** The curve of a function on numbers, or its points on ℕ and ℤ. Nothing for other functions. */
export function Curve({ kind, structure, operation, name }: { kind: Kind; structure: string; operation: string; name: string }) {
	const f = CURVES[operation];
	if (kind !== "unary" || !f || !["nat", "int", "rat", "real"].includes(structure)) return null;
	const whole = structure === "nat" || structure === "int", from = structure === "nat" ? 0 : undefined;
	return (
		<Plane key={name} title={`Curve: ${plain(name)}`} whole={whole} from={from}>
			{(seen) => whole ? points(f, seen, from).map(([x, y]) => <circle key={x} cx={seen.px(x)} cy={seen.py(y)} r={Math.min(4, 2 + seen.view.unit / 10)} />)
				: <path className="line" d={path(f, seen.view)} />}
		</Plane>
	);
}

function points(f: (x: number) => number, { left, right, bottom, top }: Seen, from = -Infinity): [number, number][] {
	const found: [number, number][] = [];
	for (let x = Math.ceil(left); x <= right; x++) {
		const y = f(x), nearest = Math.round(y);
		if (Math.abs(y - nearest) < 1e-6 && y >= bottom && y <= top && nearest >= from) found.push([x, nearest]);
	}
	return found;
}
