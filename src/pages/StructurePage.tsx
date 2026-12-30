import { useQuery } from "../db";
import { KINDS, type Algebra, type Kind } from "../model";
import { href } from "../router";
import { SeeAlso } from "../seealso";
import { AlgebraLink, indices, Loading, Missing, Sym, Wikipedia } from "../ui";

interface Structure {
	id: number;
	slug: string;
	symbol: string;
	name: string;
	description: string | null;
	kind: string;
	cardinality: string | null;
	cardinality_class: string | null;
	wikipedia: string | null;
}

export function StructuresPage() {
	const rows = useQuery<Structure & { algebras: number }>(
		"SELECT s.*, (SELECT count(*) FROM algebra a WHERE a.structure_id = s.id) AS algebras FROM structure s ORDER BY s.id");
	return (
		<main>
			<h1>Structures</h1>
			{!rows ? <Loading /> : (
				<table className="list">
					<thead><tr><th scope="col" /><th scope="col">Name</th><th scope="col">Size</th><th scope="col">Operations</th></tr></thead>
					<tbody>
						{rows.map((s) => (
							<tr key={s.id}>
								<td className="big"><a href={href(`structure/${s.slug}`)}><Sym>{s.symbol}</Sym></a></td>
								<td><a href={href(`structure/${s.slug}`)}>{s.name}</a></td>
								<td><Sym>{s.cardinality ?? (s.kind === "class" ? "proper class" : "")}</Sym></td>
								<td>{s.algebras}</td>
							</tr>
						))}
					</tbody>
				</table>
			)}
		</main>
	);
}

export function StructurePage({ slug }: { slug: string }) {
	const found = useQuery<Structure>("SELECT * FROM structure WHERE slug = ?", [slug]);
	const aliases = useQuery<{ type: string; value: string }>(
		"SELECT type, value FROM alias WHERE structure_id = (SELECT id FROM structure WHERE slug = ?)", [slug]);
	const algebras = useQuery<Algebra>(
		"SELECT a.id, a.slug, a.symbol, a.kind FROM algebra a WHERE a.structure_id = (SELECT id FROM structure WHERE slug = ?) ORDER BY a.id", [slug]);
	if (!found || !aliases || !algebras) return <main><Loading /></main>;
	const s = found[0];
	if (!s) return <Missing what={`structure “${slug}”`} />;
	const named = (type: string) => aliases.filter((a) => a.type === type).map((a) => a.value).join(", ");
	return (
		<main>
			<div className="title">
				<h1><Sym>{s.symbol}</Sym> {s.name}</h1>
				{s.description && <p className="lead">{indices(s.description)}</p>}
			</div>
			<dl className="expressions">
				{s.cardinality && <div><dt>Size</dt><dd><Sym>{s.cardinality}</Sym></dd></div>}
				{named("parameter") && <div><dt>For</dt><dd><Sym>{named("parameter")}</Sym></dd></div>}
				{named("name") && <div><dt>Also called</dt><dd>{named("name")}</dd></div>}
				{named("notation") && <div><dt>Also written</dt><dd><Sym>{named("notation")}</Sym></dd></div>}
			</dl>
			<p className="links"><Wikipedia title={s.wikipedia} /></p>
			{(Object.keys(KINDS) as Kind[]).map((kind) => {
				const group = algebras.filter((a) => a.kind === kind);
				return group.length > 0 && (
					<section key={kind}>
						<h2><a href={href(`table/${kind}`, { on: slug })}>{KINDS[kind].plural}</a></h2>
						<ul className="algebras">{group.map((a) => <li key={a.id}><AlgebraLink {...a} /></li>)}</ul>
					</section>
				);
			})}
			<SeeAlso type="structure" id={s.id} />
		</main>
	);
}
