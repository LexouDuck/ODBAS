import { useMemo, useState } from "react";
import type { Kind } from "../model";
import { plain } from "../notation";
import { cos, cosh, exp, gamma, inv, ln, power, root, scale, sin, sinh, tan, tanh, type Complex } from "./complex";
import { Plot, type Tone } from "./surface";

// A function on ℂ. Each result has two parts, but there is only one height: the real part is the
// height, and the imaginary part is the shade. So above the real line, where the result is often a
// real number, the surface follows the curve of the same function on ℝ.

// by the slug of the operation, in data/operations.toml
const FUNCTIONS: Record<string, (z: Complex) => Complex> = {
	id: (z) => z,
	pos: (z) => z,
	neg: (z) => scale(-1, z),
	conj: ([a, b]) => [a, -b],
	re: ([a]) => [a, 0],
	im: ([, b]) => [b, 0],
	abs: ([a, b]) => [Math.hypot(a, b), 0],
	sign: (z) => scale(1 / Math.hypot(...z), z),
	inv,
	exp,
	ln,
	exp2: (z) => exp(scale(Math.LN2, z)),
	log2: (z) => scale(1 / Math.LN2, ln(z)),
	log10: (z) => scale(1 / Math.LN10, ln(z)),
	sin,
	cos,
	tan,
	sinh,
	cosh,
	tanh,
	gamma,
	square: (z) => power(z, 2),
	cube: (z) => power(z, 3),
	"fourth-power": (z) => power(z, 4),
	sqrt: (z) => root(z, 2),
	cbrt: (z) => root(z, 3),
	"fourth-root": (z) => root(z, 4),
};

const real = { min: -Infinity, max: Infinity };

/** Nothing for functions on something else than ℂ. */
export function Landscape({ kind, structure, operation, symbol }: { kind: Kind; structure: string; operation: string; symbol: string }) {
	const f = FUNCTIONS[operation];
	if (kind !== "unary" || structure !== "complex" || !f) return null;
	return <Seen key={operation} f={f} name={plain(symbol.includes("…") ? symbol.replace("…", "z") : `${symbol === "¯" ? "conj" : symbol}(z)`)} />;
}

function Seen({ f, name }: { f: (z: Complex) => Complex; name: string }) {
	const [parts, setParts] = useState(true);
	const [height, tone] = useMemo((): [(a: number, b: number) => number, Tone] => parts
		? [(a, b) => f([a, b])[0], { of: (a, b) => f([a, b])[1], name: `Im ${name}` }]
		: [(a, b) => Math.hypot(...f([a, b])), {
			// an angle has no beginning nor end, so what is shown is how far it is from that of −1
			of: (a, b) => { const [x, y] = f([a, b]); return 1 - 2 * Math.abs(Math.atan2(y, x)) / Math.PI; },
			name: `angle of ${name}`, limit: 1, ends: ["±180°", "0°"],
		}], [f, name, parts]);
	return (
		<Plot f={height} numbers={real} name={parts ? `height: Re ${name}` : `height: |${name}|`} axes="z = a + bi" tone={tone} reach={3}>
			<select value={parts ? "parts" : "polar"} onChange={(event) => setParts(event.target.value === "parts")} aria-label="What the height and the shade are">
				<option value="parts">Real and imaginary part</option>
				<option value="polar">Size and angle</option>
			</select>
		</Plot>
	);
}
