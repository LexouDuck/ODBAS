import type { Kind } from "../model";
import { plain } from "../notation";
import { HEIGHT, Plane, WIDTH, type Seen } from "./plane";
import { Sym } from "../ui";
import { Lines, RELATIONS_OF_LINES } from "./lines";

// What a relation looks like. Between numbers: the points (a, b) such that a is related to b.

const divides = (a: number, b: number) => a === 0 ? b === 0 : b % a === 0;

// by the slug of the relation, in data/operations.toml
const WHOLE: Record<string, (a: number, b: number) => boolean> = {
	"eq": (a, b) => a === b,
	"ne": (a, b) => a !== b,
	"lt": (a, b) => a < b,
	"gt": (a, b) => a > b,
	"le": (a, b) => a <= b,
	"ge": (a, b) => a >= b,
	"dvd": divides,
	"not-dvd": (a, b) => !divides(a, b),
};

/** Between numbers that are not whole: which sides of the line a = b, or a = 0, and whether the line
 *  itself. a ∣ b asks for a number that a is multiplied by to give b, which is there unless a is 0. */
const REGIONS: Record<string, { line: "a = b" | "a = 0"; included: boolean; above: boolean; below: boolean; origin?: boolean }> = {
	"eq":      { line: "a = b", included: true,  above: false, below: false },
	"ne":      { line: "a = b", included: false, above: true,  below: true  },
	"lt":      { line: "a = b", included: false, above: true,  below: false },
	"gt":      { line: "a = b", included: false, above: false, below: true  },
	"le":      { line: "a = b", included: true,  above: true,  below: false },
	"ge":      { line: "a = b", included: true,  above: false, below: true  },
	"dvd":     { line: "a = 0", included: false, above: true,  below: true,  origin: true },
	"not-dvd": { line: "a = 0", included: true,  above: false, below: false, origin: false },
};

const FROM: Record<string, number | undefined> = { "nat": 0, "int": undefined, "rat": undefined, "real": undefined, "rat-positive": 0, "real-positive": 0 };

function Dots({ related, seen: { left, right, bottom, top, px, py, view } }: { related: (a: number, b: number) => boolean; seen: Seen }) {
	let dots = "";
	for (let a = Math.ceil(left); a <= right; a++) {
		for (let b = Math.ceil(bottom); b <= top; b++) {
			if (related(a, b)) dots += `M${px(a).toFixed(1)} ${py(b).toFixed(1)}h0`;
		}
	}
	return <path className="dots" strokeWidth={Math.min(8, view.unit * 0.55)} d={dots} />;
}

function Region({ line, included, above, below, origin, seen: { px, py, left, right, bottom, top } }: typeof REGIONS[string] & { seen: Seen }) {
	const floor = py(bottom), start = px(left);
	// where the line enters and leaves the picture, or beyond
	const low = Math.min(left, bottom), high = Math.max(right, top);
	const [x0, y0, x1, y1] = line === "a = b" ? [px(low), py(low), px(high), py(high)] : [px(0), floor, px(0), 0];
	return (
		<>
			<clipPath id="seen"><rect x={start} y={0} width={WIDTH - start} height={floor} /></clipPath>
			<g clipPath="url(#seen)">
				{above && <path className="region" d={`M${x0} ${y0}L${x1} ${y1}H${Math.min(start, x0) - 1}V${y0}z`} />}
				{below && <path className="region" d={`M${x0} ${y0}L${x1} ${y1}H${WIDTH + 1}V${HEIGHT + 1}H${x0}z`} />}
				<path className={`line ${included ? "" : "excluded"}`} d={`M${x0} ${y0}L${x1} ${y1}`} />
			</g>
			{origin !== undefined && <circle className={origin ? "" : "excluded"} cx={px(0)} cy={py(0)} r={4} />}
		</>
	);
}

/** Nothing for a relation that cannot be drawn. */
export function Relation({ kind, structure, relation, name, symbol }: { kind: Kind; structure: string; relation: string; name: string; symbol: string }) {
	if (kind !== "endorelation") return null;
	if (structure.startsWith("plane") && relation in RELATIONS_OF_LINES) return <Lines structure={structure} relation={relation} name={name} symbol={symbol} />;
	if (!(structure in FROM) || !(relation in WHOLE)) return null;
	const whole = structure === "nat" || structure === "int";
	return (
		<>
			<Plane key={name} title={`The related numbers: ${plain(name)}`} whole={whole} from={FROM[structure]} least={whole ? 5 : undefined} names={["a", "b"]}>
				{(seen) => whole ? <Dots related={WHOLE[relation]} seen={seen} /> : <Region {...REGIONS[relation]} seen={seen} />}
			</Plane>
			<p className="hint">The {whole ? "points" : "part of the plane"} where <Sym>a {symbol} b</Sym>{!whole && !REGIONS[relation].included && ", without the dashed line"}.</p>
		</>
	);
}
