import { useQuery } from "../db";
import { KINDS, type Algebra, type Kind } from "../model";
import { href } from "../router";
import { SeeAlso } from "../seealso";
import { AlgebraLink, Aliases, article, indices, Loading, Missing, Sym, Wikipedia } from "../ui";
import { KindTabs } from "./TablePage";
import { useSorted, type Column } from "../sort";

interface Operation {
	id: number;
	symbol: string;
	name: string;
	description: string | null;
	wikipedia: string | null;
}

// a pair, or an operation with an order, is made of operations of these kinds
const SINGLE = (Object.keys(KINDS) as Kind[]).filter((kind) => KINDS[kind].parts.length === 1);

type Listed = Operation & { slug: string; aliases: string | null; structures: number };

const COLUMNS: Record<string, Column<Listed>> = {
	symbol:      { title: "Symbol",      value: (o) => o.symbol },
	name:        { title: "Name",        value: (o) => o.name },
	description: { title: "Description", value: (o) => o.description },
	structures:  { title: "Structures",  value: (o) => o.structures, largest: true },
};

export function OperationsPage({ kind }: { kind: Kind }) {
	const rows = useQuery<Listed>(
		`SELECT o.*, (SELECT group_concat(value, ', ') FROM alias WHERE operation_id = o.id) AS aliases,
			(SELECT count(*) FROM algebra_operation ao JOIN algebra a ON a.id = ao.algebra_id WHERE ao.operation_id = o.id AND a.kind = o.kind) AS structures
		 FROM operation o WHERE o.kind = ? ORDER BY o.id`, [kind]);
	const { sorted, head } = useSorted(rows, COLUMNS);
	if (!SINGLE.includes(kind)) return <Missing what={`list of operations of the kind “${kind}”`} />;
	return (
		<main>
			<KindTabs page="operations" kind={kind} kinds={SINGLE} />
			{!sorted ? <Loading /> : (
				<table className="list described">
					<thead><tr>{Object.keys(COLUMNS).map(head)}</tr></thead>
					<tbody>
						{sorted.map((o) => (
							<tr key={o.id}>
								<td className="big"><a href={href(`operation/${kind}/${o.slug}`)}><Sym>{o.symbol}</Sym></a></td>
								<td><a href={href(`operation/${kind}/${o.slug}`)}>{o.name}</a> <Aliases names={o.aliases} /></td>
								<td>{indices(o.description)}</td>
								<td>{o.structures}</td>
							</tr>
						))}
					</tbody>
				</table>
			)}
		</main>
	);
}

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
				{o.description && <p className="lead">{indices(o.description)}</p>}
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
			<SeeAlso type="operation" id={o.id} slug={slug} kind={kind} />
		</main>
	);
}
