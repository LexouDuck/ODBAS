import { plain } from "../notation";
import { Sym } from "../ui";

// Relations between the lines of a plane: one line a, and some of the lines b that it is related to.
//
// As in proofs/lean/Odbas/Lines.lean, a line is given by three numbers (x, y, z) such that
// x² + y² + κz² = 1, where κ is the curvature of the plane, and the product of two lines says how
// they lie. So what is drawn is chosen by the very definitions that the proofs are about.

type Line = [x: number, y: number, z: number];

const near = (a: number, b: number) => Math.abs(a - b) < 1e-9;

// by the slug of the relation, in data/operations.toml. `p` is the product.
export const RELATIONS_OF_LINES: Record<string, (p: number) => boolean> = {
	"parallel": (p) => near(p * p, 1),
	"not-parallel": (p) => !near(p * p, 1),
	"limiting-parallel": (p) => near(p * p, 1),
	"not-limiting-parallel": (p) => !near(p * p, 1),
	"ultraparallel": (p) => p * p > 1 + 1e-9,
	"not-ultraparallel": (p) => p * p < 1 + 1e-9,
	"perpendicular": (p) => near(p, 0),
	"oblique": (p) => !near(p, 0) && p * p < 1 - 1e-9,
	"acute": (p) => p > 1e-9 && p < 1 - 1e-9,
	"obtuse": (p) => p < -1e-9 && p > -1 + 1e-9,
};

const SIZE = 120; // half of the picture
const turn = (degrees: number) => degrees * Math.PI / 180;
const both = (values: number[]) => values.flatMap((v) => [v, -v]);
const angles = Array.from({ length: 12 }, (_, i) => turn(15 * i));

interface Plane {
	curvature: number;
	about: string;
	a: Line;
	/** Lines of each sort, for the relations to choose from. */
	others: Line[];
	/** The visible part, going forward, then what is behind. */
	draw: (line: Line) => { front: string; back?: string };
	edge?: boolean;
}

const EUCLIDEAN: Plane = {
	curvature: 0,
	about: "",
	a: [0, 1, 0],
	others: [
		...angles.map((t): Line => [Math.sin(t), Math.cos(t), 0]),
		...both([0.35, 0.7]).map((d): Line => [0, 1, d]),
		...both([0.35, 0.7]).map((d): Line => [1, 0, d]),
	],
	draw: ([x, y, z]) => {
		// the points at a distance t of the nearest one to the middle
		const at = (t: number) => `${((x * z - y * t) * SIZE).toFixed(1)} ${(-(y * z + x * t) * SIZE).toFixed(1)}`;
		const end = Math.sqrt(Math.max(0.94 - z * z, 0));
		return { front: `M${at(end)}L${at(-end)}` };
	},
};

/** On a sphere where opposite points are the same. */
const VIEW: Line = [0, -Math.cos(turn(20)), Math.sin(turn(20))]; // from where one looks
const cross = ([a, b, c]: Line, [d, e, f]: Line): Line => [b * f - c * e, c * d - a * f, a * e - b * d];
const dot = (a: Line, b: Line) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const UP = cross(VIEW, [1, 0, 0]);

const ELLIPTIC: Plane = {
	curvature: 1,
	about: "The plane is a sphere here, where opposite points count as the same one, and its lines are the largest circles.",
	a: [0, 0, 1],
	others: [
		...Array.from({ length: 6 }, (_, i): Line => [Math.cos(turn(30 * i + 10)), Math.sin(turn(30 * i + 10)), 0]),
		...[25, 50, 70].flatMap((tilt) => [35, 145].map((t): Line => [Math.sin(turn(tilt)) * Math.cos(turn(t)), Math.sin(turn(tilt)) * Math.sin(turn(t)), Math.cos(turn(tilt))])),
	],
	edge: true,
	draw: (n) => {
		// it goes behind the sphere at `side`, a quarter of a turn before it is the nearest
		const raw = cross(VIEW, n), length = Math.hypot(...raw);
		const side = raw.map((v) => -v / length) as Line, middle = cross(n, side);
		const forward = Math.sign(dot(middle, VIEW)) || 1;
		const half = (from: number) => Array.from({ length: 33 }, (_, i) => {
			const t = turn(from + 180 * i / 32), point = side.map((v, k) => v * Math.cos(t) + middle[k] * Math.sin(t)) as Line;
			return `${(point[0] * SIZE * 0.97).toFixed(1)} ${(-dot(point, UP) * SIZE * 0.97).toFixed(1)}`;
		});
		const [first, second] = [half(0), half(180)];
		const [front, back] = forward > 0 ? [first, second] : [second, first];
		return { front: `M${front.join("L")}`, back: `M${back.join("L")}` };
	},
};

const HYPERBOLIC: Plane = {
	curvature: -1,
	about: "The plane is all inside of the disk, whose edge is infinitely far away (this is Poincaré's model). Its lines are the arcs which reach the edge at right angles.",
	a: [0, 1, 0],
	others: [
		...angles.map((t): Line => [Math.sin(t), Math.cos(t), 0]),
		...both([0.45, 1.1, 2.6]).map((z): Line => [Math.sqrt(1 + z * z), 0, z]),
		...both([0.6, 1.5, 4]).flatMap((z): Line[] => [[z, 1, z], [-z, 1, z]]),
		...both([1.12, 1.7, 3.4]).map((y): Line => [0, Math.abs(y), Math.sign(y) * Math.sqrt(y * y - 1)]),
		...both([2.4]).flatMap((x): Line[] => both([Math.sqrt(x * x + 1.5 ** 2 - 1)]).map((z): Line => [x, 1.5, z])),
	],
	edge: true,
	draw: ([x, y, z]) => {
		// it reaches the edge where cos and sin are at a right angle to (x, y, −z)
		const middle = Math.atan2(y, x), half = Math.acos(z / Math.hypot(x, y)), size = SIZE * 0.97;
		const at = (t: number) => `${(Math.cos(t) * size).toFixed(2)} ${(-Math.sin(t) * size).toFixed(2)}`;
		const [from, to] = [at(middle + half), at(middle - half)];
		return { front: Math.abs(z) < 1e-6 ? `M${from}L${to}` : `M${from}A${size / Math.abs(z)} ${size / Math.abs(z)} 0 0 ${z > 0 ? 0 : 1} ${to}` };
	},
};

export function Lines({ structure, relation, name, symbol }: { structure: string; relation: string; name: string; symbol: string }) {
	const plane = structure.includes("elliptic") ? ELLIPTIC : structure.includes("hyperbolic") ? HYPERBOLIC : EUCLIDEAN;
	const directed = structure.endsWith("oriented"), related = RELATIONS_OF_LINES[relation], { a } = plane;
	const product = (b: Line) => a[0] * b[0] + a[1] * b[1] + plane.curvature * a[2] * b[2];
	const same = (b: Line) => b.every((v, i) => near(v, a[i]));
	const others = (directed ? plane.others.flatMap((b): Line[] => [b, [-b[0], -b[1], -b[2]]]) : plane.others)
		.filter((b) => related(product(b)) && !same(b));
	const arrow = directed ? "url(#direction)" : undefined;
	return (
		<>
			<svg className="lines" viewBox="-126 -126 252 252" role="img" aria-label={`Some of the lines related to one line: ${plain(name)}`}>
				<defs>{["direction", "direction-a"].map((id) => (
					<marker key={id} id={id} viewBox="0 0 10 10" refX="9" refY="5" markerWidth="9" markerHeight="9" markerUnits="userSpaceOnUse" orient="auto"><path className={id} d="M0 1L10 5L0 9z" /></marker>
				))}</defs>
				{plane.edge && <circle className="edge" r={SIZE * 0.97} />}
				{[...others, a].map((line, i) => {
					const { front, back } = plane.draw(line), of = i === others.length ? "a" : "b";
					return <g key={i} className={of}>{back && <path className="back" d={back} />}<path d={front} markerEnd={arrow && (of === "a" ? "url(#direction-a)" : arrow)} /></g>;
				})}
			</svg>
			<p className="hint">
				The thick line is <Sym>a</Sym>. {others.length ? <>The thin ones are some of the lines <Sym>b</Sym> such that <Sym>a {symbol} b</Sym>{related(1) && <>, which <Sym>a</Sym> itself is too</>}.</>
					: <>There is no other line <Sym>b</Sym> such that <Sym>a {symbol} b</Sym>{related(1) && <>: only <Sym>a</Sym> itself</>}.</>}
				{plane.about && ` ${plane.about}`}
			</p>
		</>
	);
}
