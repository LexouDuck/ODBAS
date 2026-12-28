import { useQuery } from "../db";
import { KINDS, type Algebra, type Kind } from "../model";
import { AlgebraLink, article, Loading, Missing, Sym, Wikipedia } from "../ui";

interface Operation { id: number; symbol: string; name: string; description: string | null; wikipedia: string | null; todo: string | null }

export function OperationPage({ kind, slug }: { kind: Kind; slug: string }) {
	const found = useQuery<Operation>("SELECT * FROM operation WHERE kind = ? AND slug = ?", [kind, slug]);
	const aliases = useQuery<{ value: string }>(
		"SELECT value FROM alias WHERE operation_id = (SELECT id FROM operation WHERE kind = ? AND slug = ?)", [kind, slug]);
	const algebras = useQuery<Algebra>(
		`SELECT a.id, a.slug, a.symbol, a.kind FROM operation o JOIN algebra_operation ao ON ao.operation_id = o.id
		 JOIN algebra a ON a.id = ao.algebra_id WHERE o.kind = ? AND o.slug = ? ORDER BY a.id`, [kind, slug]);
	if (!found || !aliases || !algebras) return <main><Loading /></main>;
	const o = found[0];
	if (!o) return <Missing what={`operation “${slug}”`} />;
	return (
		<main>
			<div className="title">
				<h1>{o.symbol !== o.name && <Sym>{o.symbol} </Sym>}{o.name}</h1>
				<p className="hint">
					{article(KINDS[kind].name).replace(/^a/, "A")}.
					{aliases.length > 0 && <> Other names: {aliases.map((a) => a.value).join(", ")}.</>}
				</p>
				{o.description && <p className="lead">{o.description}</p>}
				{o.todo && <p className="todo">To confirm: {o.todo}</p>}
			</div>
			<p className="links"><Wikipedia title={o.wikipedia} /></p>
			{(Object.keys(KINDS) as Kind[]).map((k) => {
				const group = algebras.filter((a) => a.kind === k);
				return group.length > 0 && (
					<section key={k}>
						<h2>{k === kind ? "On its own" : KINDS[k].plural}</h2>
						<ul className="algebras">{group.map((a) => <li key={a.id}><AlgebraLink {...a} /></li>)}</ul>
					</section>
				);
			})}
		</main>
	);
}
