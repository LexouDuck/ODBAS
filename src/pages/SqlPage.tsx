import { useEffect, useState } from "react";
import { execute, traffic, useQuery, type Value } from "../db";
import { replace } from "../router";
import { Code, Colored, Sym } from "../ui";

const EXAMPLE = `-- Operations that are associative but not commutative
SELECT a.symbol, x.evidence, y.evidence
FROM algebra a
JOIN assertion x ON x.algebra_id = a.id AND x.status = 'holds'
JOIN property p ON p.id = x.property_id AND p.slug = 'associative'
JOIN assertion y ON y.algebra_id = a.id AND y.status = 'fails'
JOIN property q ON q.id = y.property_id AND q.slug = 'commutative'`;

export function SqlPage({ initial }: { initial: string | null }) {
	const [sql, setSql] = useState(initial ?? EXAMPLE);
	const [result, setResult] = useState<{ columns: string[]; values: Value[][] }>();
	const [message, setMessage] = useState("");
	const schema = useQuery<{ sql: string }>("SELECT sql FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%'");
	async function run() {
		setMessage("Running…");
		setResult(undefined);
		try {
			const found = await execute(sql);
			const used = await traffic();
			setResult(found);
			setMessage(`${found?.values.length ?? 0} rows.` + (used ? ` ${Math.round(used.fetched / 1024)} of ${Math.round(used.total / 1024)} KB of the database read so far.` : ""));
		} catch (error) {
			setMessage(error instanceof Error ? error.message : String(error));
		}
	}
	// A link with a query in it shows its result at once: reading is all SQL can do here.
	useEffect(() => { if (initial) run(); }, []);
	return (
		<main>
			<div className="text">
				<h1>Ask in SQL</h1>
				<p>SQLite runs in your browser, on a read-only copy. The address keeps the query, so you can share it.</p>
			</div>
			<form className="sql" onSubmit={(e) => { e.preventDefault(); replace("sql", { q: sql }); run(); }}>
				{/* The text area is see-through, on top of the same text in color, which also gives it its height. */}
				<div className="editor">
					<pre aria-hidden="true"><Colored source={sql} language="sql" />{"\n"}</pre>
					<textarea aria-label="SQL query" value={sql} onChange={(e) => setSql(e.target.value)} spellCheck={false}
						autoCapitalize="off" autoCorrect="off"
						onKeyDown={(e) => { if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) e.currentTarget.form?.requestSubmit(); }} />
				</div>
				<button type="submit">Run query</button> <output>{message}</output>
			</form>
			{result && (
				<div className="scroll">
					<table className="list">
						<thead><tr>{result.columns.map((c, i) => <th key={i} scope="col">{c}</th>)}</tr></thead>
						<tbody>{result.values.slice(0, 500).map((row, i) => <tr key={i}>{row.map((v, j) => <td key={j}><Sym>{v}</Sym></td>)}</tr>)}</tbody>
					</table>
				</div>
			)}
			<details className="schema"><summary>Tables</summary>{schema && <Code source={schema.map((s) => `${s.sql};`).join("\n\n")} language="sql" />}</details>
		</main>
	);
}
