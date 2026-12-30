import type { ReactNode } from "react";
import type { Seen } from "./plane";

// The functions on ℝ that cannot be drawn as a line that follows their values, as Curve does.

/** By the slug of the operation, in data/operations.toml. */
export const STRANGE: Record<string, (seen: Seen) => ReactNode> = {
	dirichlet: rows,
	thomae: fractions,
};

/** Both rows have holes everywhere: next to each point of one, there are points of the other. */
function rows({ px, py, left, right }: Seen) {
	return <path className="line dense" d={[0, 1].map((y) => `M${px(left)} ${py(y)}H${px(right)}`).join("")} />;
}

/** A point for each fraction p/q, at the height 1/q, until these are too low to be told apart. */
function fractions({ px, py, left, right, view }: Seen) {
	const points: string[] = [], most = Math.min(400, view.unit / 1.5);
	for (let q = 1; q <= most && points.length < 6000; q++) {
		for (let p = Math.ceil(left * q); p <= right * q; p++) {
			if (divisor(p, q) === 1) points.push(`M${px(p / q).toFixed(1)} ${py(1 / q).toFixed(1)}h0`);
		}
	}
	return (
		<>
			<path className="line dense" d={`M${px(left)} ${py(0)}H${px(right)}`} />
			<path className="dots" strokeWidth={Math.min(6, 2 + view.unit / 36)} d={points.join("")} />
		</>
	);
}

function divisor(a: number, b: number): number {
	return b ? divisor(b, a % b) : Math.abs(a);
}
