import { useQuery } from "../db";
import type { Kind } from "../model";
import { algebraHref, Loading, Rule, Sym } from "../ui";

interface Row { id: number; type: string; algebra: string; symbol: string; slug: string; name: string; raw: string | null; explanation: string; rule: string | null }
interface Todo { what: string; path: string; name: string; symbol: string; todo: string }

export function CorrectionsPage() {
	const conflicts = useQuery<Row>(
		`SELECT c.id, c.type, a.slug AS algebra, a.symbol, p.slug, p.name, c.raw, c.explanation, r.text AS rule
		 FROM conflict c JOIN algebra a ON a.id = c.algebra_id JOIN property p ON p.id = c.property_id LEFT JOIN rule r ON r.id = c.rule_id
		 ORDER BY c.type, a.slug LIKE '%/empty/%', a.id, p.id`);
	const todos = useQuery<Todo>(
		`SELECT 'Structure' AS what, 'structure/' || slug AS path, name, symbol, todo FROM structure WHERE todo IS NOT NULL
		 UNION ALL SELECT 'Operation', NULL, name, symbol, todo FROM operation WHERE todo IS NOT NULL
		 UNION ALL SELECT 'Property', 'property/' || kind || '/' || slug, name, '', todo FROM property WHERE todo IS NOT NULL`);
	if (!conflicts || !todos) return <main><Loading /></main>;
	return (
		<main>
			<div className="text">
				<h1>To correct</h1>
				<p>Cells of the tables that cannot be right, because a checked proof says otherwise or because they contradict each other. The database shows the proved value.</p>
			</div>
			<table className="list">
				<thead><tr><th scope="col">Algebra</th><th scope="col">Property</th><th scope="col">Cell</th><th scope="col">Why</th></tr></thead>
				<tbody>
					{conflicts.map((c) => (
						<tr key={c.id}>
							<td><a href={algebraHref(c.algebra)} title={c.algebra as Kind}><Sym>{c.symbol}</Sym></a></td>
							<td><a href={algebraHref(c.algebra, c.slug)}>{c.name}</a></td>
							<td><code>{c.raw}</code></td>
							<td>{c.explanation}{c.rule && <> (<Rule text={c.rule} kind={c.algebra.split("/")[0] as Kind} />)</>}</td>
						</tr>
					))}
				</tbody>
			</table>
			<div className="text">
				<h2>To confirm</h2>
				<p>Entries whose meaning had to be guessed, or whose definition looks doubtful.</p>
			</div>
			<table className="list">
				<thead><tr><th scope="col">Entry</th><th scope="col">Question</th></tr></thead>
				<tbody>
					{todos.map((t) => (
						<tr key={t.what + t.name + t.symbol}><td>{t.what} {t.path ? <a href={`#/${t.path}`}>{t.name}</a> : t.name} {t.symbol !== t.name && <Sym>{t.symbol}</Sym>}</td><td>{t.todo}</td></tr>
					))}
				</tbody>
			</table>
		</main>
	);
}
