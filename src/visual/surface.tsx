import { useEffect, useMemo, useRef, useState } from "react";
import { Controls, useGestures } from "./gestures";
import type { Kind } from "../model";
import { plain } from "../notation";
import { label, multiples, round } from "./plane";

// A binary operation on numbers, seen from the side: a and b on the floor, and the result as the
// height. It is a surface, or a point for each pair when the numbers are whole.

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
	mod: (a, b) => a - Math.abs(b) * Math.floor(a / Math.abs(b)),
	rem: (a, b) => a % b,
	min: Math.min,
	max: Math.max,
	meet: Math.min,
	join: Math.max,
	gcd,
	"bit-xor": (a, b) => a ^ b,
	lcm: (a, b) => a && b ? Math.abs(a * b) / gcd(a, b) : 0,
};

interface Numbers { whole?: boolean; min: number; max: number; zero?: false }

// by the slug of the structure, in data/structures.toml. On ℚ, ^ and √ are only defined here and
// there, which cannot be drawn.
const NUMBERS: Record<string, Numbers> = {
	"nat": { whole: true, min: 0, max: Infinity },
	"nat-nonzero": { whole: true, min: 1, max: Infinity },
	"int": { whole: true, min: -Infinity, max: Infinity },
	"int-nonzero": { whole: true, min: -Infinity, max: Infinity, zero: false },
	"rat": { min: -Infinity, max: Infinity },
	"rat-nonzero": { min: -Infinity, max: Infinity },
	"rat-nonneg": { min: 0, max: Infinity },
	"rat-positive": { min: 0, max: Infinity },
	"real": { min: -Infinity, max: Infinity },
	"real-nonzero": { min: -Infinity, max: Infinity },
	"real-nonneg": { min: 0, max: Infinity },
	"real-positive": { min: 0, max: Infinity },
	"interval-01": { min: 0, max: 1 },
	"interval-11": { min: -1, max: 1 },
};

type Point = [a: number, b: number, height: number]; // each from −1 to 1 when it is in the box
interface Shape { points: Point[]; height: number }
interface Scene { from: number; to: number; low: number; high: number; shapes: Shape[] }

/** What there is to see for a and b up to `range`. */
function build(f: (a: number, b: number) => number, numbers: Numbers, range: number): Scene {
	const from = Math.max(-range, numbers.min), to = Math.min(range, numbers.max);
	const { whole } = numbers;
	const inside = (x: number) => Number.isFinite(x) && (!whole || Math.abs(x - Math.round(x)) < 1e-9)
		&& x >= numbers.min && x <= numbers.max && (numbers.zero !== false || x !== 0);
	const axis = whole ? multiples(1, from, to).filter(inside) : Array.from({ length: 31 }, (_, i) => from + (to - from) * i / 30);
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

	const across = (x: number) => 2 * (x - from) / (to - from) - 1, up = (x: number) => 2 * (x - low) / (high - low) - 1;
	const shapes: Shape[] = [];
	if (whole) {
		for (const a of axis) for (const b of axis) {
			const y = value(a, b);
			if (inside(y) && y >= low && y <= high) shapes.push({ points: [[across(a), across(b), up(y)], [across(a), across(b), up(0)]], height: up(y) });
		}
		return { from, to, low, high, shapes };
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
		if (points.length > 2) shapes.push({ points, height: points.reduce((sum, p) => sum + p[2], 0) / points.length });
	};
	const size = (to - from) / 30;
	for (const a of axis.slice(0, -1)) for (const b of axis.slice(0, -1)) patch(a, b, size, 2);
	return { from, to, low, high, shapes };
}

/** What is left of a polygon under the top of the box (side 1), or above its bottom (side −1). */
function cut(points: Point[], side: 1 | -1): Point[] {
	return points.flatMap((p, i) => {
		const q = points[(i + 1) % points.length], isIn = p[2] * side <= 1, share = (side - p[2]) / (q[2] - p[2]);
		const crossing: Point[] = isIn === q[2] * side <= 1 ? [] : [[p[0] + (q[0] - p[0]) * share, p[1] + (q[1] - p[1]) * share, side]];
		return isIn ? [p, ...crossing] : crossing;
	});
}

interface View { turn: number; tilt: number; range: number }

function draw(canvas: HTMLCanvasElement, scene: Scene, view: View, whole: boolean, name: string) {
	const ctx = canvas.getContext("2d")!;
	const { width, height } = canvas.getBoundingClientRect(), dots = devicePixelRatio || 1;
	canvas.width = width * dots;
	canvas.height = height * dots;
	ctx.scale(dots, dots);
	const style = getComputedStyle(canvas), color = (variable: string) => style.getPropertyValue(variable).trim();
	const rgb = (variable: string) => color(variable).match(/[0-9a-f]{1,2}/gi)!.slice(0, 3).map((x) => parseInt(x.padEnd(2, x), 16));
	const pale = rgb("--rule"), strong = rgb("--link");
	const shade = (h: number) => `rgb(${pale.map((c, i) => Math.round(c + (strong[i] - c) * (0.15 + 0.425 * (h + 1)))).join()})`;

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
	const { from, to, low, high } = scene, along = round((to - from) / 5), upward = Math.max(round((high - low) / 5), whole ? 1 : 0);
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
			ctx.fillStyle = shade(shape.height);
			ctx.fill();
			ctx.strokeStyle = color("--page");
			ctx.stroke();
		} else {
			ctx.closePath();
			ctx.fillStyle = shade(shape.height);
			ctx.fill();
			ctx.strokeStyle = shade(shape.height - 0.35);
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
	ctx.fillText(name, 10, 16);
}

/** Nothing for operations on something else than numbers. */
export function Surface({ kind, structure, operation, symbol }: { kind: Kind; structure: string; operation: string; symbol: string }) {
	const f = FUNCTIONS[operation], numbers = NUMBERS[structure];
	if (kind !== "binary" || f === undefined || !numbers || (structure === "rat" && ["pow", "root"].includes(operation))) return null;
	const name = plain(operation === "pow" ? "a^{b}" : operation === "root" ? "the b-th root of a" : `a ${symbol} b`);
	return <Plot key={`${structure}/${operation}`} f={f} numbers={numbers} name={name} reach={operation === "pow" && !numbers.whole ? 3 : 6} />;
}

/** At first, a and b go up to `reach`. */
function Plot({ f, numbers, name, reach }: { f: (a: number, b: number) => number; numbers: Numbers; name: string; reach: number }) {
	const whole = numbers.whole ?? false, bounded = numbers.max < Infinity;
	const [start] = useState<View>({ turn: 0.6, tilt: 0.45, range: bounded ? numbers.max : numbers.min >= 0 && whole ? 10 : reach });
	const [view, setView] = useState(start);
	const [redraw, setRedraw] = useState(0);
	const canvas = useRef<HTMLCanvasElement>(null);
	const zoom = (factor: number) => setView((v) => ({ ...v, range: Math.min(Math.max(v.range / factor, whole ? 2 : 0.01), bounded ? numbers.max : whole ? 16 : 1000) }));
	const gestures = useGestures(canvas, {
		move: (dx, dy) => setView((v) => ({ ...v, turn: v.turn + dx * 4, tilt: Math.min(Math.max(v.tilt + dy * 2, 0), Math.PI / 2) })),
		zoom,
		reset: () => setView(start),
	});
	const range = whole ? Math.round(view.range) : view.range;
	const scene = useMemo(() => build(f, numbers, range), [f, numbers, range]);
	useEffect(() => draw(canvas.current!, scene, view, whole, name), [scene, view, whole, name, redraw]);
	useEffect(() => {
		const again = () => setRedraw((n) => n + 1);
		const size = new ResizeObserver(again), dark = matchMedia("(prefers-color-scheme: dark)");
		size.observe(canvas.current!);
		dark.addEventListener("change", again);
		document.fonts.ready.then(again);
		return () => { size.disconnect(); dark.removeEventListener("change", again); };
	}, []);
	return (
		<figure className="plot">
			<canvas ref={canvas} role="img" tabIndex={0} {...gestures}
				aria-label={`${whole ? "Points" : "Surface"} whose height is ${name}, for a and b from ${label(scene.from, 1)} to ${label(scene.to, 1)}`} />
			<Controls zoom={zoom} reset={view === start ? undefined : () => setView(start)} verb="turn" />
		</figure>
	);
}
