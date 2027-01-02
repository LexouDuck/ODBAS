import { useQuery } from "../db";
import { ALIASES, KINDS, LANGUAGE, STATUS, STATUSES, type Assertion, type Kind, type Language, type Property, sourceUrl } from "../model";
import { href } from "../router";
import { Curve } from "../visual/curve";
import { CayleyTable, Graph, TruthTable } from "../visual/figure";
import { Landscape } from "../visual/landscape";
import { Relation } from "../visual/relation";
import { Surface } from "../visual/surface";
import { Venn } from "../visual/venn";
import { SeeAlsoAlgebra } from "../seealso";
import { algebraHref, Aliases, article, Code, EvidenceTag, Folded, indices, Loading, lower, Mark, Missing, PartialOperation, spoken, Sym, Wikipedia } from "../ui";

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
	definition: string | null;
	variables: string | null;
};

interface Definition {
	id: number;
	language: Language;
	source: string;
	library: string | null;
	path: string | null;
	line: number | null;
	end_line: number | null;
	used: number;
}

function DefinitionItem({ definition: d }: { definition: Definition }) {
	return (
		<div className="written">
			<Code source={d.source} language={d.language} />
			{d.path && (
				<p className="links">
					<a href={sourceUrl(d.path, d.line, d.end_line)}>{d.library ? d.path.replace(/^.*?\/blob\/[^/]+\/(src\/)?/, "") : d.path}</a>
					{d.library === "Lean" && <span>library of Lean</span>}
				</p>
			)}
		</div>
	);
}

/** What the operations are called in a proof language, and how they are defined there. */
function InProofs({ language, expression, definitions }: { language: Language; expression: string; definitions: Definition[] }) {
	// an expression such as "fun a b c => 0 ≤ c ∧ c < |b| ∧ …" is the definition already
	const enough = expression.startsWith("(fun") && definitions.filter((d) => !d.used).length > 3;
	const shown = enough ? [] : definitions.filter((d) => !d.used);
	const used = definitions.filter((d) => !shown.includes(d));
	return (
		<Folded title={LANGUAGE[language]} count={1 + shown.length}>
			<Code source={expression} language={language} />
			{shown.map((d) => <DefinitionItem key={d.id} definition={d} />)}
			{used.length > 0 && (
				<details className="used">
					<summary>What {shown.length > 1 ? "these definitions use" : "this definition uses"} <span className="count">{used.length}</span></summary>
					{used.map((d) => <DefinitionItem key={d.id} definition={d} />)}
				</details>
			)}
		</Folded>
	);
}

const GROUPS: [string, (r: Row) => boolean][] = [
	...STATUSES.map((status): [string, (r: Row) => boolean] => [STATUS[status].title, (r) => r.status === status]),
	["Not proved yet", (r) => !r.status],
];

export function AlgebraPage({ slug }: { slug: string }) {
	const heads = useQuery<Head>(`
		SELECT a.id, a.symbol, a.kind, a.note, a.truth_table, a.cayley_table, s.elements, s.slug AS structure, s.name AS structure_name, s.symbol AS structure_symbol
		FROM algebra a JOIN structure s ON s.id = a.structure_id WHERE a.slug = ?`, [slug]);
	const operations = useQuery<Operation>(`
		SELECT o.slug, o.kind, o.name, o.symbol, o.description, o.wikipedia FROM algebra a JOIN algebra_operation ao ON ao.algebra_id = a.id
		JOIN operation o ON o.id = ao.operation_id WHERE a.slug = ? ORDER BY ao.position`, [slug]);
	const expressions = useQuery<{ language: Language; expression: string }>(`
		SELECT e.language, e.expression FROM algebra a JOIN algebra_expression e ON e.algebra_id = a.id WHERE a.slug = ? ORDER BY e.language = 'lean' DESC, e.language = 'rocq' DESC`, [slug]);
	const definitions = useQuery<Definition>(`
		SELECT d.id, d.language, d.source, d.library, d.path, d.line, d.end_line, x.used FROM algebra a JOIN algebra_definition x ON x.algebra_id = a.id
		JOIN definition d ON d.id = x.definition_id WHERE a.slug = ? ORDER BY x.position`, [slug]);
	const rows = useQuery<Row>(`
		SELECT p.id, p.slug, p.name, p.kind, ${ALIASES}, p.composite, p.definition, p.variables, x.status, x.evidence, x.detail
		FROM algebra a JOIN property p ON p.kind = a.kind LEFT JOIN assertion x ON x.algebra_id = a.id AND x.property_id = p.id
		WHERE a.slug = ? ORDER BY p.composite DESC, CASE WHEN p.composite THEN -p.id ELSE p.id END`, [slug]);
	if (!heads || !operations || !rows || !expressions || !definitions) return <main><Loading /></main>;
	const head = heads[0];
	if (!head) return <Missing what={`algebra “${slug}”`} />;
	const algebra = { kind: head.kind, structure: head.structure_symbol, operations: operations.map((o) => o.symbol) };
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
				<Relation kind={head.kind} structure={head.structure} relation={operations[0].slug} name={head.symbol} symbol={operations[0].symbol} />
				<Surface kind={head.kind} structure={head.structure} operation={operations[0].slug} symbol={operations[0].symbol} />
				<Landscape kind={head.kind} structure={head.structure} operation={operations[0].slug} symbol={operations[0].symbol} />
				<Venn kind={head.kind} structure={head.structure} operations={operations} />
				{rows.some((r) => r.slug === "closed" && (r.status === "fails" || r.status === "nearly")) && (
					<PartialOperation symbol={operations[0].symbol} />
				)}
				{head.note && <p>{indices(head.note)}</p>}
				<p className="links">{operations.map((o) => <Wikipedia key={o.symbol} title={o.wikipedia} />)}</p>
			</div>
			<div className="columns">
				{GROUPS.map(([title, test]) => {
					const group = rows.filter(test);
					if (!group.length) return null;
					return (
						<section key={title}>
							<h2>{title} <span className="count">{group.length}</span></h2>
							<ul className="facts">
								{group.map((r) => (
									<li key={r.id}>
										<a href={algebraHref(slug, r.slug)} title={spoken(r, algebra) ?? undefined}><Mark status={r.status} /> <span>{r.name}</span></a>
										<Aliases names={r.aliases} />
										{r.detail && <span className="detail math"><Sym>{r.detail}</Sym></span>}
										{r.evidence && <EvidenceTag evidence={r.evidence} />}
									</li>
								))}
							</ul>
						</section>
					);
				})}
			</div>
			{expressions.length > 0 && (
				<section>
					<h2>Definitions</h2>
					{expressions.map((e) => <InProofs key={e.language} {...e} definitions={definitions.filter((d) => d.language === e.language)} />)}
				</section>
			)}
			<SeeAlsoAlgebra slug={slug} structure={head.structure_symbol} />
		</main>
	);
}
