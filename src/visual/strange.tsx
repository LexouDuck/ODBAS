import type { ReactNode } from "react";
import type { Seen } from "./plane";

// The functions on ℝ that cannot be drawn as a line that follows their values, as Curve does.

/** By the slug of the operation, in data/operations.toml. */
export const STRANGE: Record<string, (seen: Seen) => ReactNode> = {
	dirichlet: rows,
};

/** Both rows have holes everywhere: next to each point of one, there are points of the other. */
function rows({ px, py, left, right }: Seen) {
	return <path className="line dense" d={[0, 1].map((y) => `M${px(left)} ${py(y)}H${px(right)}`).join("")} />;
}
