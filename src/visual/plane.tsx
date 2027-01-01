import { useRef, useState, type ReactNode } from "react";
import { Controls, useGestures } from "./gestures";

// A piece of the plane with its axes, that one can move and zoom. Functions and relations on numbers
// are drawn on it.

export const WIDTH = 416, HEIGHT = 288;

/** What is in the middle, and how many pixels there are to 1. */
export interface View {
	x: number;
	y: number;
	unit: number;
}

/** What is seen, and where things go on the picture. */
export interface Seen {
	view: View;
	left: number;
	right: number;
	bottom: number;
	top: number;
	px: (x: number) => number;
	py: (y: number) => number;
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

const START = 32;

interface Props {
	/** What it says to those who cannot see it. */
	title: string;
	/** Whether there is only something at whole numbers. */
	whole: boolean;
	/** On ℕ, there is nothing to see below 0, in either direction. */
	from?: number;
	/** How many pixels there are to 1 at first. */
	unit?: number;
	least?: number;
	names?: [across: string, up: string];
	children: (seen: Seen) => ReactNode;
}

export function Plane({ title, whole, from = -Infinity, unit: initial = START, least = whole ? 1.5 : 1e-3, names, children }: Props) {
	// some room is left for the numbers beside the axes
	const bound = (v: View): View => ({ ...v,
		x: Math.max(v.x, from + (WIDTH / 2 - 36) / v.unit), y: Math.max(v.y, from + (HEIGHT / 2 - 24) / v.unit) });
	const start = bound({ x: 0, y: 0, unit: initial });
	const [view, setView] = useState(start);
	const svg = useRef<SVGSVGElement>(null);
	const move = (dx: number, dy: number) => setView((v) => bound({ ...v, x: v.x - dx * WIDTH / v.unit, y: v.y + dy * HEIGHT / v.unit }));
	// what is at (x, y) stays there; these go from −0.5 to 0.5
	const zoom = (factor: number, x = 0, y = 0) => setView((v) => {
		const unit = Math.min(Math.max(v.unit * factor, least), whole ? 300 : 1e6);
		const moved = (size: number) => size / v.unit - size / unit;
		return bound({ x: v.x + x * moved(WIDTH), y: v.y - y * moved(HEIGHT), unit });
	});
	const reset = () => setView(start);
	const gestures = useGestures(svg, { move, zoom, reset });

	const px = (x: number) => WIDTH / 2 + (x - view.x) * view.unit, py = (y: number) => HEIGHT / 2 - (y - view.y) * view.unit;
	const halfWidth = WIDTH / 2 / view.unit, halfHeight = HEIGHT / 2 / view.unit;
	const left = Math.max(view.x - halfWidth, from), bottom = Math.max(view.y - halfHeight, from), right = view.x + halfWidth, top = view.y + halfHeight;
	const step = Math.max(round(44 / view.unit), whole ? 1 : 0);
	const xs = multiples(step, left, right), ys = multiples(step, bottom, top);
	// the numbers stay beside their axis, or at the edge when it is out of sight
	const besideX = Math.min(Math.max(py(0) + 15, 13), HEIGHT - 5), besideY = Math.min(Math.max(px(0) - 5, 34), WIDTH - 4);
	return (
		<figure className="plot">
			<svg ref={svg} className="curve" viewBox={`0 0 ${WIDTH} ${HEIGHT}`} role="img" aria-label={title} tabIndex={0} {...gestures}>
				<path className="grid" d={xs.map((x) => `M${px(x)} 0V${py(bottom)}`).join("") + ys.map((y) => `M${px(left)} ${py(y)}H${WIDTH}`).join("")} />
				<path className="axes" d={`M${px(left)} ${py(0)}H${WIDTH}M${px(0)} 0V${py(bottom)}`} />
				{children({ view, left, right, bottom, top, px, py })}
				{xs.map((x) => Math.abs(x) > step / 2 && <text key={`x${x}`} x={px(x)} y={besideX} textAnchor="middle">{label(x, step)}</text>)}
				{ys.map((y) => Math.abs(y) > step / 2 && <text key={`y${y}`} x={besideY} y={py(y) + 4} textAnchor="end">{label(y, step)}</text>)}
				{names && <text className="name" x={WIDTH - 8} y={Math.min(Math.max(py(0) - 7, 14), HEIGHT - 8)} textAnchor="end">{names[0]}</text>}
				{names && <text className="name" x={Math.min(Math.max(px(0) + 7, 8), WIDTH - 16)} y={14}>{names[1]}</text>}
			</svg>
			<Controls zoom={zoom} reset={view.x === start.x && view.y === start.y && view.unit === start.unit ? undefined : reset} verb="move" />
		</figure>
	);
}
