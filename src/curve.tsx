import { useRef, useState } from "react";
import { Controls, useGestures } from "./gestures";
import type { Kind } from "./model";
import { plain } from "./notation";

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

const WIDTH = 416, HEIGHT = 288;

/** What is in the middle, and how many pixels there are to 1. */
interface View { x: number; y: number; unit: number }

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

/** 1, 2 or 5, times a power of ten: the first that is not below `least`. */
export function round(least: number): number {
	const power = 10 ** Math.floor(Math.log10(least));
	return power * [1, 2, 5, 10].find((n) => n * power >= least * (1 - 1e-9))!;
}

export function multiples(step: number, from: number, to: number): number[] {
	const first = Math.ceil(from / step);
	return Array.from({ length: Math.max(0, Math.floor(to / step) - first + 1) }, (_, i) => (first + i) * step);
}

/** The label of a mark on an axis: as many decimals as the step between the marks needs. */
export const label = (value: number, step: number) =>
	value.toFixed(Math.max(0, -Math.floor(Math.log10(step) + 1e-9))).replace("-", "−");

/** The curve of a function on numbers, or its points on ℕ and ℤ. Nothing for other functions. */
export function Curve(props: { kind: Kind; structure: string; operation: string; name: string }) {
	const f = CURVES[props.operation];
	return props.kind === "unary" && f !== undefined && ["nat", "int", "rat", "real"].includes(props.structure)
		? <Plot key={props.name} f={f} {...props} /> : null;
}

const START: View = { x: 0, y: 0, unit: 32 };

function Plot({ f, structure, name }: { f: (x: number) => number; structure: string; name: string }) {
	const whole = structure === "nat" || structure === "int";
	const [view, setView] = useState(START);
	const svg = useRef<SVGSVGElement>(null);
	const move = (dx: number, dy: number) => setView((v) => ({ ...v, x: v.x - dx * WIDTH / v.unit, y: v.y + dy * HEIGHT / v.unit }));
	// what is at (x, y) stays there; these go from −0.5 to 0.5
	const zoom = (factor: number, x = 0, y = 0) => setView((v) => {
		const unit = Math.min(Math.max(v.unit * factor, whole ? 1.5 : 1e-3), whole ? 300 : 1e6);
		const moved = (size: number) => size / v.unit - size / unit;
		return { x: v.x + x * moved(WIDTH), y: v.y - y * moved(HEIGHT), unit };
	});
	const gestures = useGestures(svg, { move, zoom, reset: () => setView(START) });

	const px = (x: number) => WIDTH / 2 + (x - view.x) * view.unit, py = (y: number) => HEIGHT / 2 - (y - view.y) * view.unit;
	const halfWidth = WIDTH / 2 / view.unit, halfHeight = HEIGHT / 2 / view.unit;
	const step = Math.max(round(44 / view.unit), whole ? 1 : 0);
	const xs = multiples(step, view.x - halfWidth, view.x + halfWidth), ys = multiples(step, view.y - halfHeight, view.y + halfHeight);
	// the numbers stay beside their axis, or at the edge when it is out of sight
	const besideX = Math.min(Math.max(py(0) + 15, 13), HEIGHT - 5), besideY = Math.min(Math.max(px(0) - 5, 34), WIDTH - 4);
	const points: [number, number][] = [];
	for (let x = Math.ceil(view.x - halfWidth); whole && x <= view.x + halfWidth; x++) {
		if (structure === "nat" && x < 0) continue;
		const y = f(x), nearest = Math.round(y);
		if (Math.abs(y - nearest) < 1e-6 && Math.abs(y - view.y) <= halfHeight && (structure === "int" || nearest >= 0)) points.push([x, nearest]);
	}
	return (
		<figure className="plot">
			<svg ref={svg} className="curve" viewBox={`0 0 ${WIDTH} ${HEIGHT}`} role="img" aria-label={`Curve: ${plain(name)}`} tabIndex={0} {...gestures}>
				<path className="grid" d={xs.map((x) => `M${px(x)} 0V${HEIGHT}`).join("") + ys.map((y) => `M0 ${py(y)}H${WIDTH}`).join("")} />
				<path className="axes" d={`M0 ${py(0)}H${WIDTH}M${px(0)} 0V${HEIGHT}`} />
				{whole ? points.map(([x, y]) => <circle key={x} cx={px(x)} cy={py(y)} r={Math.min(4, 2 + view.unit / 10)} />) : <path className="line" d={path(f, view)} />}
				{xs.map((x) => Math.abs(x) > step / 2 && <text key={`x${x}`} x={px(x)} y={besideX} textAnchor="middle">{label(x, step)}</text>)}
				{ys.map((y) => Math.abs(y) > step / 2 && <text key={`y${y}`} x={besideY} y={py(y) + 4} textAnchor="end">{label(y, step)}</text>)}
			</svg>
			<Controls zoom={zoom} reset={view === START ? undefined : () => setView(START)} verb="move" />
		</figure>
	);
}
