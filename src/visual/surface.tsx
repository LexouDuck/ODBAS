import { useEffect, useMemo, useRef, useState, type ReactNode } from "react";
import { Controls, useGestures } from "./gestures";
import type { Kind } from "../model";
import { parse, plain, type Part } from "../notation";
import { useTheme } from "../theme";
import { label, multiples, round } from "./plane";

// A binary operation on numbers, seen from the side: a and b on the floor, and the result as the
// height. It is a surface, or a point for each pair when the numbers are whole. The higher, the
// darker, unless the shade is used to show something else.

const gcd = (a: number, b: number): number => b ? gcd(b, a % b) : Math.abs(a);
const root = (a: number, b: number) => a < 0 && Math.abs(b % 2) === 1 ? -((-a) ** (1 / b)) : a ** (1 / b);

// by the slug of the operation, in data/operations.toml
const FUNCTIONS: Record<string, (a: number, b: number) => number> = {
	add: (a, b) => a + b,
	sub: (a, b) => a - b,
	mul: (a, b) => a * b,
	div: (a, b) => a / b,
	pow: (a, b) => a ** b,
	root: (a, b) => b ? root(a, b) : NaN,
	tetration: (a, b) => b < 0 ? NaN : b ? a ** FUNCTIONS.tetration(a, b - 1) : 1, // b is whole
	mod: (a, b) => a - Math.abs(b) * Math.floor(a / Math.abs(b)),
	rem: (a, b) => a % b,
	min: Math.min,
	max: Math.max,
	meet: Math.min,
	join: Math.max,
	gcd,
	"bit-xor": (a, b) => a ^ b,
	lcm: (a, b) => a && b ? Math.abs(a * b) / gcd(a, b) : 0,
	mean: (a, b) => (a + b) / 2,
	"mean-geometric": (a, b) => Math.sqrt(a * b),
	"mean-harmonic": (a, b) => 2 * a * b / (a + b),
	distance: (a, b) => Math.abs(a - b),
	"add-speeds": (a, b) => (a + b) / (1 + a * b),
	// probabilities, and degrees of truth from 0 to 1
	"or-prob": (a, b) => a + b - a * b,
	"xor-prob": (a, b) => a + b - 2 * a * b,
	"and-luk": (a, b) => Math.max(a + b - 1, 0),
	"or-luk": (a, b) => Math.min(a + b, 1),
	"imp-luk": (a, b) => Math.min(1 - a + b, 1),
	"imp-godel": (a, b) => a <= b ? 1 : b,
	"imp-goguen": (a, b) => a <= b ? 1 : b / a,
};

export interface Numbers {
	whole?: boolean;
	min: number;
	max: number;
	zero?: false;
}

// by the slug of the structure, in data/structures.toml. On ℚ, ^ and √ are only defined here and
// there, which cannot be drawn. Neither can ↑↑ be when only one of the two numbers has to be whole.
const NUMBERS: Record<string, Numbers> = {
	"nat":              { whole: true, min: 0,         max: Infinity },
	"nat-nonzero":      { whole: true, min: 1,         max: Infinity },
	"int":              { whole: true, min: -Infinity, max: Infinity },
	"int-nonzero":      { whole: true, min: -Infinity, max: Infinity, zero: false },
	"rat":              {              min: -Infinity, max: Infinity },
	"rat-nonzero":      {              min: -Infinity, max: Infinity },
	"rat-nonneg":       {              min: 0,         max: Infinity },
	"rat-positive":     {              min: 0,         max: Infinity },
	"real":             {              min: -Infinity, max: Infinity },
	"real-nonzero":     {              min: -Infinity, max: Infinity },
	"real-nonneg":      {              min: 0,         max: Infinity },
	"real-positive":    {              min: 0,         max: Infinity },
	"interval-01":      {              min: 0,         max: 1 },
	"interval-11":      {              min: -1,        max: 1 },
	"interval-11-open": {              min: -1,        max: 1 },
};

const STEPS = 30;

/** The first round number that is not below x: finer than for the marks of an axis. */
const near = (x: number) => { const unit = round(x) / 10; return Math.ceil(x / unit - 1e-9) * unit; };

type Point = [a: number, b: number, height: number]; // each from −1 to 1 when it is in the box
interface Shape {
	points: Point[];
	shade: number;
}
interface Scene {
	from: number;
	to: number;
	low: number;
	high: number;
	limit: number;
	shapes: Shape[];
}

/** What the shade shows, from −limit to limit. */
export interface Tone {
	of: (a: number, b: number) => number;
	name: string;
	limit?: number;
	ends?: [low: string, high: string];
}

/** What there is to see for a and b up to `range`. */
function build(f: (a: number, b: number) => number, numbers: Numbers, range: number, tone?: Tone): Scene {
	const from = Math.max(-range, numbers.min), to = Math.min(range, numbers.max);
	const { whole } = numbers;
	const inside = (x: number) => Number.isFinite(x) && (!whole || Math.abs(x - Math.round(x)) < 1e-9)
		&& x >= numbers.min && x <= numbers.max && (numbers.zero !== false || x !== 0);
	const axis = whole ? multiples(1, from, to).filter(inside) : Array.from({ length: STEPS + 1 }, (_, i) => from + (to - from) * i / STEPS);
	// off the grid, where many operations jump or have no value
	const hair = whole ? 0 : (to - from) * 1e-6;
	const value = (a: number, b: number) => f(a + hair, b + hair * 2);

	// the box holds every result, unless a few of them are far away from the others
	const found = axis.flatMap((a) => axis.map((b) => value(a, b)).filter(inside)).sort((x, y) => x - y);
	const at = (part: number) => found[Math.round(part * (found.length - 1))] ?? 0;
	const usual = [Math.min(at(0.08), 0), Math.max(at(0.92), 0)], width = usual[1] - usual[0] || 1;
	const least = Math.max(at(0), usual[0] - width / 2), most = Math.min(at(1), usual[1] + width / 2);
	const mark = Math.max(round((Math.max(most, 0) - Math.min(least, 0) || 1) / 6), whole ? 1 : 0);
	const low = Math.floor(Math.min(least, 0) / mark + 1e-6) * mark, high = Math.ceil(Math.max(most, 0) / mark - 1e-6) * mark;

	// what is shown by the shade is often as large, but for a few places
	const tones = tone && !tone.limit ? axis.flatMap((a) => axis.map((b) => Math.abs(tone.of(a + hair, b + hair * 2)))).filter(Number.isFinite).sort((x, y) => x - y) : [];
	const usualTone = tones[Math.round(0.92 * (tones.length - 1))] ?? 0, limit = tone?.limit ?? (usualTone > 1e-9 ? near(usualTone) : 0);
	const across = (x: number) => 2 * (x - from) / (to - from) - 1, up = (x: number) => 2 * (x - low) / (high - low) - 1;
	const shapes: Shape[] = [];
	if (whole) {
		for (const a of axis) for (const b of axis) {
			const y = value(a, b);
			if (inside(y) && y >= low && y <= high) shapes.push({ points: [[across(a), across(b), up(y)], [across(a), across(b), up(0)]], shade: up(y) });
		}
		return { from, to, low, high, limit, shapes };
	}
	/** Whether the results jump between two places: they stay as far apart however near one looks. */
	const jumps = (a0: number, b0: number, a1: number, b1: number) => {
		let y0 = value(a0, b0), y1 = value(a1, b1);
		const first = Math.abs(y1 - y0);
		if (first < (high - low) / 20) return false;
		for (let i = 0; i < 7; i++) {
			const a = (a0 + a1) / 2, b = (b0 + b1) / 2, y = value(a, b);
			if (!Number.isFinite(y)) return true;
			if (Math.abs(y - y0) > Math.abs(y1 - y)) { a1 = a; b1 = b; y1 = y; } else { a0 = a; b0 = b; y0 = y; }
		}
		return Math.abs(y1 - y0) > first / 4;
	};
	const patch = (a0: number, b0: number, size: number, depth: number) => {
		const a1 = a0 + size, b1 = b0 + size;
		const corners = [[a0, b0], [a1, b0], [a1, b1], [a0, b1]] as const;
		const heights = corners.map(([a, b]) => value(a, b));
		if (heights.every((y) => !Number.isFinite(y)) || heights.every((y) => y < low) || heights.every((y) => y > high)) return;
		if (!heights.every(Number.isFinite) || corners.some(([a, b], i) => jumps(a, b, ...corners[(i + 1) % 4]))) {
			if (depth) for (const a of [a0, a0 + size / 2]) for (const b of [b0, b0 + size / 2]) patch(a, b, size / 2, depth - 1);
			return;
		}
		let points = corners.map(([a, b], i): Point => [across(a), across(b), up(heights[i])]);
		points = cut(cut(points, 1), -1);
		if (points.length < 3) return;
		// in the middle of the patch, as there may be a jump along its edge
		const shade = limit ? tone!.of(a0 + size / 2, b0 + size / 2) / limit : points.reduce((sum, p) => sum + p[2], 0) / points.length;
		shapes.push({ points, shade: Number.isFinite(shade) ? Math.min(Math.max(shade, -1), 1) : 0 });
	};
	const size = (to - from) / STEPS;
	for (const a of axis.slice(0, -1)) for (const b of axis.slice(0, -1)) patch(a, b, size, 2);
	return { from, to, low, high, limit, shapes };
}

/** What is left of a polygon under the top of the box (side 1), or above its bottom (side −1). */
function cut(points: Point[], side: 1 | -1): Point[] {
	return points.flatMap((p, i) => {
		const q = points[(i + 1) % points.length], isIn = p[2] * side <= 1, share = (side - p[2]) / (q[2] - p[2]);
		const crossing: Point[] = isIn === q[2] * side <= 1 ? [] : [[p[0] + (q[0] - p[0]) * share, p[1] + (q[1] - p[1]) * share, side]];
		return isIn ? [p, ...crossing] : crossing;
	});
}

interface View {
	turn: number;
	tilt: number;
	range: number;
}

function draw(canvas: HTMLCanvasElement, scene: Scene, view: View, whole: boolean, names: string[], tone?: Tone) {
	const ctx = canvas.getContext("2d")!;
	const { width, height } = canvas.getBoundingClientRect(), dots = devicePixelRatio || 1;
	canvas.width = width * dots;
	canvas.height = height * dots;
	ctx.scale(dots, dots);
	const style = getComputedStyle(canvas), color = (variable: string) => style.getPropertyValue(variable).trim();
	const rgb = (variable: string) => color(variable).match(/[0-9a-f]{1,2}/gi)!.slice(0, 3).map((x) => parseInt(x.padEnd(2, x), 16));
	// a shade that has something to say of its own goes further, from almost white to almost black
	const stops = (tone && scene.limit ? ["--tint", "--link", "--ink"] : ["--rule", "--link"]).map(rgb);
	const shade = (h: number) => {
		const place = (tone && scene.limit ? Math.max(h, -1) + 1 : 0.3 + 0.85 * (h + 1)) / 2 * (stops.length - 1);
		const i = Math.min(Math.floor(place), stops.length - 2);
		return `rgb(${stops[i].map((c, j) => Math.round(c + (stops[i + 1][j] - c) * (place - i))).join()})`;
	};

	const scale = Math.min(width / 3.4, height / 3.15), sin = Math.sin(view.turn), cos = Math.cos(view.turn), rise = Math.cos(view.tilt), fall = Math.sin(view.tilt);
	const away = ([a, b]: Point) => a * sin + b * cos;
	const project = (p: Point): [number, number] =>
		[width / 2 + scale * (p[0] * cos - p[1] * sin), height / 2 - scale * (p[2] * 0.8 * rise + away(p) * fall)];
	const line = (points: Point[]) => {
		ctx.beginPath();
		points.forEach((p, i) => ctx[i ? "lineTo" : "moveTo"](...project(p)));
	};

	// the floor and the two walls at the back, with the marks of the axes
	const backA = sin >= 0 ? 1 : -1, backB = cos >= 0 ? 1 : -1;
	const { from, to, low, high, limit } = scene, along = round((to - from) / 5), upward = Math.max(round((high - low) / 5), whole ? 1 : 0);
	const marks = multiples(whole ? Math.max(along, 1) : along, from, to), levels = multiples(upward, low, high);
	const across = (x: number) => 2 * (x - from) / (to - from) - 1, up = (x: number) => 2 * (x - low) / (high - low) - 1;
	ctx.lineWidth = 1;
	ctx.strokeStyle = color("--rule");
	for (const x of marks.map(across)) {
		line([[x, -backB, -1], [x, backB, -1], [x, backB, 1]]);
		ctx.stroke();
		line([[-backA, x, -1], [backA, x, -1], [backA, x, 1]]);
		ctx.stroke();
	}
	for (const y of levels.map(up)) {
		line([[-backA, backB, y], [backA, backB, y], [backA, -backB, y]]);
		ctx.stroke();
	}
	ctx.strokeStyle = color("--soft");
	for (const y of low < 0 && high > 0 ? [-1, up(0)] : [-1]) { // the floor, and where the result is 0
		line([[-1, -1, y], [1, -1, y], [1, 1, y], [-1, 1, y], [-1, -1, y]]);
		ctx.stroke();
	}

	// what is far away is drawn first, and what is nearer over it
	const depth = (s: Shape) => s.points.reduce((sum, p) => sum + away(p) * rise - p[2] * 0.8 * fall, 0) / s.points.length;
	ctx.lineJoin = "round";
	for (const { shape } of scene.shapes.map((shape) => ({ shape, depth: depth(shape) })).sort((s, t) => t.depth - s.depth)) {
		line(shape.points);
		if (whole) {
			const [x, y] = project(shape.points[0]), size = Math.min(4.5, scale * 0.9 / (to - from + 1) + 1);
			ctx.strokeStyle = color("--rule");
			ctx.stroke();
			ctx.beginPath();
			ctx.arc(x, y, size, 0, 2 * Math.PI);
			ctx.fillStyle = shade(shape.shade);
			ctx.fill();
			ctx.strokeStyle = color("--page");
			ctx.stroke();
		} else {
			ctx.closePath();
			ctx.fillStyle = shade(shape.shade);
			ctx.fill();
			ctx.strokeStyle = shade(shape.shade - 0.35);
			ctx.lineWidth = 0.75;
			ctx.stroke();
		}
	}

	ctx.font = `12px ${style.getPropertyValue("--serif")}`;
	ctx.textAlign = "center";
	ctx.textBaseline = "middle";
	ctx.lineWidth = 3;
	const write = (text: string, p: Point, ink = "--soft") => {
		const [x, y] = project(p);
		ctx.strokeStyle = color("--page");
		ctx.strokeText(text, x, y);
		ctx.fillStyle = color(ink);
		ctx.fillText(text, x, y);
	};
	const far = 1.14;
	for (const x of marks) {
		write(label(x, along), [across(x), -backB * far, -1]);
		write(label(x, along), [-backA * far, across(x), -1]);
	}
	// the heights go along the edge that is furthest to the left
	const [edgeA, edgeB] = [[backA, -backB], [-backA, backB]].sort((p, q) => project([p[0], p[1], 0])[0] - project([q[0], q[1], 0])[0])[0];
	ctx.textAlign = "right";
	for (const y of levels) write(label(y, upward), [edgeA * (edgeA === backA ? 1 : far), edgeB * (edgeB === backB ? 1 : far), up(y)]);
	ctx.textAlign = "center";
	ctx.font = `italic 15px ${style.getPropertyValue("--serif")}`;
	write("a", [0, -backB * 1.35, -1], "--ink");
	write("b", [-backA * 1.35, 0, -1], "--ink");
	ctx.textAlign = "left";
	ctx.fillStyle = color("--ink");
	/** Writes text with its indices and exponents in place, and says where it ends. */
	const typeset = (parts: Part[], x: number, y: number, size: number): number => parts.reduce((at, part) => {
		if (typeof part !== "string") return typeset(part.parts, at, y + size * (part.shift === "sub" ? 0.3 : -0.35), size * 0.7);
		ctx.font = `italic ${size}px ${style.getPropertyValue("--serif")}`;
		ctx.fillText(part, at, y);
		return at + ctx.measureText(part).width;
	}, x);
	names.forEach((name, i) => typeset(parse(name), 10, 16 + 19 * i, 15));
	ctx.font = `italic 15px ${style.getPropertyValue("--serif")}`;
	if (!tone || !limit) return;
	// which shade is what
	const bar = 72, left = width - bar - 26, ends = tone.ends ?? [`−${+limit.toPrecision(3)}`, `${+limit.toPrecision(3)}`];
	ctx.textAlign = "center";
	ctx.fillText(tone.name, Math.min(left + bar / 2, width - 8 - ctx.measureText(tone.name).width / 2), 16);
	for (let x = 0; x < bar; x++) {
		ctx.fillStyle = shade(2 * x / (bar - 1) - 1);
		ctx.fillRect(left + x, 28, 1.5, 10);
	}
	ctx.font = `12px ${style.getPropertyValue("--serif")}`;
	ctx.fillStyle = color("--soft");
	ctx.fillText(ends[0], left, 47);
	ctx.fillText(ends[1], left + bar, 47);
}

/** Nothing for operations on something else than numbers. */
export function Surface({ kind, structure, operation, symbol }: { kind: Kind; structure: string; operation: string; symbol: string }) {
	const f = FUNCTIONS[operation], numbers = NUMBERS[structure];
	if (kind !== "binary" || f === undefined || !numbers || (structure === "rat" && ["pow", "root"].includes(operation)) || (operation === "tetration" && !numbers.whole)) return null;
	const name = operation === "pow" ? "a^{b}" : operation === "root" ? "the b-th root of a" : `a ${symbol} b`;
	const reach = operation === "tetration" || operation === "pow" && !numbers.whole ? 3 : numbers.whole && numbers.min >= 0 ? 10 : 6;
	return <Plot key={`${structure}/${operation}`} f={f} numbers={numbers} name={name} reach={reach} />;
}

/** At first, a and b go up to `reach`. */
export function Plot({ f, numbers, name, axes, tone, reach, children }: {
	f: (a: number, b: number) => number; numbers: Numbers; name: string; reach: number;
	/** What a and b are, if it has to be said. */
	axes?: string;
	tone?: Tone;
	/** More controls. */
	children?: ReactNode;
}) {
	const whole = numbers.whole ?? false, bounded = numbers.max < Infinity;
	const [start] = useState<View>({ turn: 0.6, tilt: 0.45, range: bounded ? numbers.max : reach });
	const [view, setView] = useState(start);
	const [redraw, setRedraw] = useState(0);
	const theme = useTheme();
	const canvas = useRef<HTMLCanvasElement>(null);
	const zoom = (factor: number) => setView((v) => ({ ...v, range: Math.min(Math.max(v.range / factor, whole ? 2 : 0.01), bounded ? numbers.max : whole ? 16 : 1000) }));
	const gestures = useGestures(canvas, {
		move: (dx, dy) => setView((v) => ({ ...v, turn: v.turn + dx * 4, tilt: Math.min(Math.max(v.tilt + dy * 2, 0), Math.PI / 2) })),
		zoom,
		reset: () => setView(start),
	});
	const range = whole ? Math.round(view.range) : view.range;
	const scene = useMemo(() => build(f, numbers, range, tone), [f, numbers, range, tone]);
	useEffect(() => draw(canvas.current!, scene, view, whole, axes ? [axes, name] : [name], tone), [scene, view, whole, name, axes, tone, redraw, theme]);
	useEffect(() => {
		const again = () => setRedraw((n) => n + 1);
		const size = new ResizeObserver(again);
		size.observe(canvas.current!);
		document.fonts.ready.then(again);
		return () => size.disconnect();
	}, []);
	return (
		<figure className="plot">
			<canvas ref={canvas} role="img" tabIndex={0} {...gestures}
				aria-label={`${whole ? "Points" : "Surface"} whose height is ${plain(name).replace("height: ", "")}${tone ? `, and whose shade is ${tone.name}` : ""}, for a and b from ${label(scene.from, 1)} to ${label(scene.to, 1)}`} />
			<Controls zoom={zoom} reset={view === start ? undefined : () => setView(start)} verb="turn">{children}</Controls>
		</figure>
	);
}
