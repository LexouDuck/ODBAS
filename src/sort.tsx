import type { ReactNode } from "react";
import { replace, useRoute } from "./router";
import { plain } from "./notation";

// Lists that are sorted by clicking on the head of a column: once, twice for the other way, and once
// more for the order of the catalogue. The address says how, so that "back" and links keep it.

type Value = string | number | null | undefined;
export interface Column<Row> {
	title: string;
	value: (row: Row) => Value;
	/** For numbers: the largest ones are the first that one wants to see. */
	largest?: boolean;
}

const compare = (a: Value, b: Value) => {
	if (a === b) return 0;
	if (a === null || a === undefined || a === "") return 1; // the ones without any go last
	if (b === null || b === undefined || b === "") return -1;
	return typeof a === "number" && typeof b === "number" ? a - b : plain(String(a)).localeCompare(plain(String(b)), "en", { numeric: true });
};

export function useSorted<Row>(rows: Row[] | undefined, columns: Record<string, Column<Row>>): { sorted: Row[] | undefined; head: (key: string) => ReactNode } {
	const { path, search } = useRoute();
	const [, down, by] = /^(-?)(.*)$/.exec(search.get("sort") ?? "")!;
	const column = Object.hasOwn(columns, by) ? columns[by] : undefined;
	const empty = (v: Value) => v === null || v === undefined || v === "";
	const sorted = column && rows ? [...rows].sort((x, y) => {
		const a = column.value(x), b = column.value(y), order = compare(a, b);
		return down && !empty(a) && !empty(b) ? -order : order;
	}) : rows;
	const head = (key: string) => {
		const { title, largest } = columns[key];
		const now = by === key ? (down ? "-" : "+") : "";
		const first = largest ? "-" : "+", second = largest ? "+" : "-";
		const next = now === "" ? first : now === first ? second : "";
		const go = () => {
			const others = Object.fromEntries([...search].filter(([name]) => name !== "sort"));
			replace(path.map(encodeURIComponent).join("/"), next ? { ...others, sort: `${next === "-" ? "-" : ""}${key}` } : others);
		};
		return (
			<th key={key} scope="col" aria-sort={now ? (now === "-" ? "descending" : "ascending") : undefined}>
				<button type="button" onClick={go}>{title}</button>
			</th>
		);
	};
	return { sorted, head };
}
