import type { Kind } from "../model";
import { plain } from "../notation";
import { gamma } from "./complex";
import { HEIGHT, multiples, Plane, WIDTH, type Seen, type View } from "./plane";
import { STRANGE } from "./strange";

/** ∫ from 0 to x of the bell curve, by Simpson's rule. */
function erf(x: number): number {
	const steps = 40, h = x / steps, bell = (t: number) => Math.exp(-t * t);
	let sum = bell(0) + bell(x);
	for (let i = 1; i < steps; i++) sum += (i % 2 ? 4 : 2) * bell(i * h);
	return sum * h / 3 * 2 / Math.sqrt(Math.PI);
}

/** Going down into one of the two halves of the staircase, until it is too small to matter. */
function cantor(x: number): number {
	let height = 0;
	for (let step = 1 / 2; step > 1e-9; step /= 2) {
		if (x <= 0) return height;
		if (x >= 1) return height + 2 * step;
		if (x > 1 / 3) height += step;
		x = x > 1 / 3 ? 3 * x - 2 : 3 * x;
	}
	return height;
}

function totient(n: number): number {
	let count = n;
	for (const p of divisors(n)) if (prime(p)) count = count / p * (p - 1);
	return count;
}

function divisors(n: number): number[] {
	const small = Array.from({ length: Math.floor(Math.sqrt(n)) }, (_, i) => i + 1).filter((d) => n % d === 0);
	return [...new Set([...small, ...small.map((d) => n / d)])];
}

const prime = (n: number) => n > 1 && divisors(n).length === 2;

const primes = [2];
function nthPrime(n: number): number {
	for (let next = primes.at(-1)! + 1; primes.length < n; next++) if (primes.every((p) => p * p > next || next % p)) primes.push(next);
	return primes[n - 1];
}

function fibonacci(n: number): number {
	let [a, b] = [0, 1];
	for (let i = 0; i < n && a < Infinity; i++) [a, b] = [b, a + b];
	return a;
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
	factorial: (n) => gamma([n + 1, 0])[0],
	gamma: (x) => gamma([x, 0])[0],
	square: (x) => x ** 2,
	cube: (x) => x ** 3,
	"fourth-power": (x) => x ** 4,
	sqrt: Math.sqrt,
	cbrt: Math.cbrt,
	"fourth-root": (x) => Math.sqrt(Math.sqrt(x)),
	exp: Math.exp,
	ln: Math.log,
	exp2: (x) => 2 ** x,
	log2: Math.log2,
	log10: Math.log10,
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
	sinh: Math.sinh,
	cosh: Math.cosh,
	tanh: Math.tanh,
	arsinh: Math.asinh,
	arcosh: Math.acosh,
	artanh: Math.atanh,
	flat: (x) => Math.exp(-1 / x ** 2),
	cantor,
	totient,
	"divisor-count": (n) => n ? divisors(n).length : NaN,
	"nth-prime": nthPrime,
	fibonacci,
	collatz: (n) => n % 2 ? 3 * n + 1 : n / 2,
	not: (x) => 1 - x,
	"circle-height": (x) => Math.sqrt(1 - x ** 2),
	"double-angle": (x) => 2 * x ** 2 - 1,
};

/** By the slug of the structure: the numbers that a function goes from and to. */
const NUMBERS: Record<string, { whole?: boolean; min?: number; max?: number; unit?: number }> = {
	nat: { whole: true, min: 0 },
	int: { whole: true },
	rat: {},
	real: {},
	"interval-01": { min: 0, max: 1, unit: 130 },
	"interval-11": { min: -1, max: 1, unit: 110 },
	"interval-11-open": { min: -1, max: 1, unit: 110 },
};

/** Those that are first seen from closer or from further than the others: the pixels that there are to 1. */
const UNITS: Record<string, number> = { dirichlet: 110, thomae: 110, weierstrass: 64, cantor: 110, totient: 14, "divisor-count": 14, "nth-prime": 14, collatz: 14 };

/** The functions that only have a value for some of the numbers, away from each other. On ℚ, 2ˣ has no
 *  value between two whole numbers: 2^(1/2) is not a fraction. */
const POINTS: Record<string, (seen: Seen) => [x: number, y: number][]> = {
	"rat/exp2": ({ view, left, right }) => wholes(view, left, right).map((n) => [n, 2 ** n]),
	"rat/log2": ({ view, bottom, top }) => wholes(view, bottom, top).map((n) => [2 ** n, n]),
	"rat/log10": ({ view, bottom, top }) => wholes(view, bottom, top).map((n) => [10 ** n, n]),
};

/** From far away, not all of them: there is no more than one every two pixels. */
const wholes = ({ unit }: View, from: number, to: number) => multiples(Math.max(1, Math.ceil(2 / unit)), from, to);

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
	const curve = CURVES[operation], strange = structure === "real" && STRANGE[operation], numbers = NUMBERS[structure];
	if (kind !== "unary" || !(curve || strange) || !numbers) return null;
	const { whole = false, min: from, max: to } = numbers;
	const f = to === undefined ? curve : (x: number) => x >= from! && x <= to ? curve(x) : NaN;
	const some = whole ? (seen: Seen) => points(f, seen, from) : POINTS[`${structure}/${operation}`];
	return (
		<Plane key={name} title={`Curve: ${plain(name)}`} whole={whole} from={whole ? from : undefined} unit={numbers.unit ?? UNITS[operation]}>
			{(seen) => strange ? strange(seen) : some ? some(seen).map(([x, y]) => <circle key={`${x} ${y}`} cx={seen.px(x)} cy={seen.py(y)} r={Math.min(4, 2 + seen.view.unit / 10)} />)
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
