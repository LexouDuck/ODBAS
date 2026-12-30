import { Sym } from "../ui";
import { plain } from "../notation";

// What an operation looks like: its table of results, its arrows, or its curve.

/** `values` are the results for (T,T), (T,F), (F,T), (F,F), or for T and F. */
export function TruthTable({ values, symbol }: { values: string; symbol: string }) {
	const letters = values.length === 2 ? ["a"] : ["a", "b"];
	const say = letters.length === 2 ? `a ${symbol} b` : applied(symbol, "a");
	return (
		<table className="truth">
			<thead><tr>{letters.map((x) => <th key={x} scope="col"><Sym>{x}</Sym></th>)}<th scope="col"><Sym>{say}</Sym></th></tr></thead>
			<tbody>
				{[...values].map((value, i) => (
					<tr key={i}>
						{letters.map((x, j) => <td key={x}>{i >> (letters.length - 1 - j) & 1 ? "F" : "T"}</td>)}
						<td className={value === "T" ? "true" : "false"}>{value}</td>
					</tr>
				))}
			</tbody>
		</table>
	);
}

const applied = (symbol: string, to: string) => symbol.includes("…") ? symbol.replace("…", to) : `${symbol}(${to})`;

/** The results of an operation on a few elements, as a line for each a, with a word for each b. Those
 *  of a function are on a single line. */
export function CayleyTable({ rows, elements, symbol }: { rows: string; elements: string; symbol: string }) {
	const names = elements.split(" ");
	if (!rows.includes("\n") && names.length > 1) {
		return (
			<table className="truth">
				<thead><tr><th scope="col"><Sym>a</Sym></th><th scope="col"><Sym>{applied(symbol, "a")}</Sym></th></tr></thead>
				<tbody>{rows.split(" ").map((value, i) => <tr key={names[i]}><td>{names[i]}</td><td>{value}</td></tr>)}</tbody>
			</table>
		);
	}
	return (
		<table className="cayley">
			<thead><tr><th scope="col"><Sym>a {symbol} b</Sym></th>{names.map((b) => <th key={b} scope="col">{b}</th>)}</tr></thead>
			<tbody>
				{rows.split("\n").map((row, i) => (
					<tr key={names[i]}>
						<th scope="row">{names[i]}</th>
						{row.split(" ").map((value, j) => <td key={names[j]}>{value}</td>)}
					</tr>
				))}
			</tbody>
		</table>
	);
}

/** An order on a few elements, from the bottom up. Lines only join those with nothing in between, as the
 *  rest follows from them (a Hasse diagram). */
function Order({ names, below, name }: { names: string[]; below: boolean[][]; name: string }) {
	const all = names.map((_, i) => i), under = (i: number, j: number) => i !== j && below[i][j];
	// the length of the longest way down, and up
	const depth = (i: number): number => Math.max(0, ...all.filter((j) => under(j, i)).map((j) => depth(j) + 1));
	const height = (i: number): number => Math.max(0, ...all.filter((j) => under(i, j)).map((j) => height(j) + 1));
	const total = Math.max(...all.map(depth)), rank = all.map((i) => (depth(i) + total - height(i)) / 2);
	// what is comparable with everything is in the middle, and the others are in columns, one above another
	const columns: number[][] = [];
	for (const i of all.filter((i) => all.some((j) => !below[i][j] && !below[j][i])).sort((i, j) => rank[i] - rank[j])) {
		const column = columns.find((c) => under(c[c.length - 1], i));
		if (column) column.push(i); else columns.push([i]);
	}
	const x = all.map((i) => { const c = columns.findIndex((column) => column.includes(i)); return c < 0 ? 0 : (c - (columns.length - 1) / 2) * 80; });
	const y = rank.map((r) => (total / 2 - r) * 62), top = total * 31 + 20;
	return (
		<figure className="order">
			<svg className="graph" viewBox={`-170 ${-top} 340 ${2 * top}`} role="img" aria-label={`The elements from the smallest to the largest: ${plain(name)}`}>
				{all.flatMap((i) => all.filter((j) => under(i, j) && !all.some((k) => under(i, k) && under(k, j))).map((j) => {
					const dx = x[j] - x[i], dy = y[j] - y[i], gap = 15 / Math.hypot(dx, dy);
					return <line key={`${i} ${j}`} x1={x[i] + dx * gap} y1={y[i] + dy * gap} x2={x[j] - dx * gap} y2={y[j] - dy * gap} />;
				}))}
				{names.map((element, i) => <text key={element} x={x[i]} y={y[i]} textAnchor="middle" dominantBaseline="central">{element}</text>)}
			</svg>
			<figcaption className="hint">An element is below another when lines go up from it to the other.</figcaption>
		</figure>
	);
}

/** A relation on a few elements: an arrow goes from a to b when they are related. */
export function Graph({ rows, elements, name }: { rows: string; elements: string; name: string }) {
	const names = elements.split(" "), related = rows.split("\n").map((row) => row.split(" ").map((value) => value === "T"));
	const all = names.map((_, i) => i);
	const isOrder = all.every((i) => related[i][i] && all.every((j) => (i === j || !related[i][j] || !related[j][i]) && all.every((k) => !related[i][j] || !related[j][k] || related[i][k])));
	if (isOrder) return <Order names={names} below={related} name={name} />;
	const place = names.map((_, i) => {
		const angle = 2 * Math.PI * i / names.length - Math.PI / 2;
		return { x: 120 * Math.cos(angle), y: 105 * Math.sin(angle) };
	});
	return (
		<svg className="graph" viewBox="-170 -130 340 250" role="img" aria-label={`Arrows between the related elements: ${plain(name)}`}>
			<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto"><path d="M0 0L10 5L0 10z" /></marker></defs>
			{related.flatMap((row, i) => row.map((is, j) => {
				if (!is || i === j) return null;
				// from the edge of one name to the edge of the other
				const [p, q] = [place[i], place[j]], dx = q.x - p.x, dy = q.y - p.y;
				const gap = 1 / Math.hypot(dx / 38, dy / 17);
				return <line key={`${i} ${j}`} x1={p.x + dx * gap} y1={p.y + dy * gap} x2={q.x - dx * gap} y2={q.y - dy * gap} markerEnd="url(#arrow)" />;
			}))}
			{names.map((element, i) => <text key={element} x={place[i].x} y={place[i].y} textAnchor="middle" dominantBaseline="central">{element}</text>)}
		</svg>
	);
}
