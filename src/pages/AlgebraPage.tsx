import { useQuery } from "../db";
import { ALIASES, KINDS, LANGUAGE, type Assertion, type Kind, type Language, type Property } from "../model";
import { href } from "../router";
import { Curve } from "../curve";
import { CayleyTable, Graph, TruthTable } from "../figure";
import { Surface } from "../surface";
import { SeeAlsoAlgebra } from "../seealso";
import { algebraHref, Aliases, article, Code, EvidenceTag, indices, Loading, lower, Mark, Missing, PartialOperation, Sym, Wikipedia } from "../ui";

interface Head {
	id: number;
	symbol: string;
	kind: Kind;
	note: string | null;
	truth_table: string | null;
	cayley_table: string | null;
	elements: string;
	structure: string;
	structure_name: string;
	structure_symbol: string;
}
interface Operation {
	slug: string;
	kind: Kind;
	name: string;
	symbol: string;
	description: string | null;
	wikipedia: string | null;
}
type Row = Property & Partial<Assertion> & {
	composite: number;
};

const GROUPS: [string, (r: Row) => boolean][] = [
	["Holds", (r) => r.status === "holds"],
	["Fails", (r) => r.status === "fails" || r.status === "partial"],
	["Not known", (r) => !r.status || r.status === "unknown"],
	["Does not apply", (r) => r.status === "not-applicable"],
];

export function AlgebraPage({ slug }: { slug: string }) {
	const heads = useQuery<Head>(
		`SELECT a.id, a.symbol, a.kind, a.note, a.truth_table, a.cayley_table, s.elements, s.slug AS structure, s.name AS structure_name, s.symbol AS structure_symbol
		 FROM algebra a JOIN structure s ON s.id = a.structure_id WHERE a.slug = ?`, [slug]);
	const operations = useQuery<Operation>(
		`SELECT o.slug, o.kind, o.name, o.symbol, o.description, o.wikipedia FROM algebra a JOIN algebra_operation ao ON ao.algebra_id = a.id
		 JOIN operation o ON o.id = ao.operation_id WHERE a.slug = ? ORDER BY ao.position`, [slug]);
	const expressions = useQuery<{ language: Language; expression: string }>(
		"SELECT e.language, e.expression FROM algebra a JOIN algebra_expression e ON e.algebra_id = a.id WHERE a.slug = ? ORDER BY e.language = 'lean' DESC, e.language", [slug]);
	const rows = useQuery<Row>(
		`SELECT p.id, p.slug, p.name, p.kind, ${ALIASES}, p.composite, x.status, x.evidence, x.detail
		 FROM algebra a JOIN property p ON p.kind = a.kind LEFT JOIN assertion x ON x.algebra_id = a.id AND x.property_id = p.id
		 WHERE a.slug = ? ORDER BY p.composite DESC, CASE WHEN p.composite THEN -p.id ELSE p.id END`, [slug]);
	if (!heads || !operations || !rows || !expressions) return <main><Loading /></main>;
	const head = heads[0];
	if (!head) return <Missing what={`algebra “${slug}”`} />;
	return (
		<main>
			<div className="title">
				<h1><Sym>{head.symbol}</Sym></h1>
				<p className="hint">
					{operations.map((o, i) => <span key={o.slug}>{i > 0 && (i === operations.length - 1 ? " and " : ", ")}<a href={href(`operation/${o.kind}/${o.slug}`)}>{i ? lower(o.name) : o.name}</a></span>)}
					{" "}on the <a href={href(`structure/${head.structure}`)}>{lower(head.structure_name)}</a>, {article(KINDS[head.kind].name)}.
				</p>
				{operations.map((o) => o.description && <p key={o.slug} className={operations.length === 1 ? "lead" : ""}>{operations.length > 1 && <Sym>{o.symbol}: </Sym>}{indices(o.description)}</p>)}
				{head.truth_table && <TruthTable values={head.truth_table} symbol={operations[0].symbol} />}
				{head.cayley_table && (head.kind === "endorelation"
					? <Graph rows={head.cayley_table} elements={head.elements} name={head.symbol} />
					: <CayleyTable rows={head.cayley_table} elements={head.elements} symbol={operations[0].symbol} />)}
				<Curve kind={head.kind} structure={head.structure} operation={operations[0].slug} name={head.symbol} />
				<Surface kind={head.kind} structure={head.structure} operation={operations[0].slug} symbol={operations[0].symbol} />
				{rows.some((r) => r.slug === "closed" && (r.status === "fails" || r.status === "partial")) && (
					<PartialOperation symbol={operations[0].symbol} />
				)}
				{head.note && <p>{indices(head.note)}</p>}
				<p className="links">{operations.map((o) => <Wikipedia key={o.symbol} title={o.wikipedia} />)}</p>
			</div>
			<div className="columns">
				{GROUPS.map(([title, test]) => {
					const group = rows.filter(test);
					if (title === "Does not apply" && !group.length) return null;
					return (
						<section key={title}>
							<h2>{title} <span className="count">{group.length}</span></h2>
							<ul className="facts">
								{group.map((r) => (
									<li key={r.id}>
										<a href={algebraHref(slug, r.slug)}><Mark status={r.status} evidence={r.evidence} /> <span>{r.name}</span></a>
										<Aliases names={r.aliases} />
										{r.detail && <span className="detail math">{r.detail}</span>}
										{r.evidence && r.status !== "not-applicable" && <EvidenceTag evidence={r.evidence} />}
									</li>
								))}
							</ul>
						</section>
					);
				})}
			</div>
			{expressions.length > 0 && (
				<section>
					<h2>In proofs</h2>
					{expressions.map((e) => <div key={e.language}><h3>{LANGUAGE[e.language]}</h3><Code source={e.expression} language={e.language} /></div>)}
				</section>
			)}
			<SeeAlsoAlgebra slug={slug} structure={head.structure_symbol} />
		</main>
	);
}
