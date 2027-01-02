import { useMemo, useState, type ReactNode } from "react";
import { useQuery } from "../db";
import { KINDS, sourceUrl, type Kind, type Status } from "../model";
import { href } from "../router";
import { Evaluation, read, type Candidate, type Literal } from "../rules";
import { useSorted, type Column } from "../sort";
import { algebraHref, Code, indices, Loading, Mark, Missing, Rule, Sym } from "../ui";
import { KindTabs } from "./TablePage";

interface Details {
	id: number;
	kind: Kind;
	slug: string;
	origin: "definition" | "theorem";
	text: string;
	uses: number;
	path: string | null;
	line: number | null;
	source: string | null;
}

const ORIGIN = { definition: "Definition", theorem: "Theorem" };
const COLUMNS: Record<string, Column<Details>> = {
	rule:   { title: "Rule", value: (r) => r.text },
	origin: { title: "Kind", value: (r) => ORIGIN[r.origin] },
	uses:   { title: "Used", value: (r) => r.uses, largest: true },
};

export function RulesPage({ kind }: { kind: Kind }) {
	const rows = useQuery<Details>("SELECT id, kind, slug, origin, text, uses FROM rule WHERE kind = ? ORDER BY origin = 'definition', id", [kind]);
	const { sorted, head } = useSorted(rows, COLUMNS);
	if (!(kind in KINDS)) return <Missing what={`kind “${kind}”`} />;
	return (
		<main>
			<KindTabs page="rules" kind={kind} />
			<p>What follows from what. A theorem has a proof in Lean. A definition says what a property is made of. Each one is used to fill in cells of the table, without a proof of their own.</p>
			{!sorted ? <Loading /> : (
				<table className="list">
					<thead><tr>{Object.keys(COLUMNS).map(head)}</tr></thead>
					<tbody>
						{sorted.map((r) => (
							<tr key={r.id}>
								<td><Rule text={r.text} kind={kind} /></td><td><a href={href(`rule/${kind}/${r.slug}`)}>{ORIGIN[r.origin]}</a></td><td>{r.uses}</td>
							</tr>
						))}
					</tbody>
				</table>
			)}
		</main>
	);
}

export function RulePage({ kind, slug }: { kind: Kind; slug: string }) {
	const found = useQuery<Details>("SELECT * FROM rule WHERE kind = ? AND slug = ?", [kind, slug]);
	if (!found) return <main><Loading /></main>;
	if (!found[0]) return <Missing what={`rule “${slug}”`} />;
	return <RuleDetails key={found[0].id} r={found[0]} />;
}

const FEW = 24;

function Few<Item>({ items, children }: { items: Item[]; children: (item: Item) => ReactNode }) {
	const [all, setAll] = useState(false);
	return (
		<ul className="algebras">
			{items.slice(0, all ? undefined : FEW).map(children)}
			{!all && items.length > FEW && <li><button type="button" className="more" onClick={() => setAll(true)}>{items.length - FEW} more</button></li>}
		</ul>
	);
}
const Algebras = ({ list, property }: { list: Candidate[]; property?: string }) => (
	<Few items={list}>{(a) => <li key={a.slug}><a href={algebraHref(a.slug, property)}><Sym>{a.symbol}</Sym></a></li>}</Few>
);

function RuleDetails({ r }: { r: Details }) {
	const { kind, origin } = r;
	const properties = useQuery<{ kind: Kind; slug: string; definition: string | null; variables: string | null }>(`
		SELECT DISTINCT p.kind, p.slug, p.definition, p.variables FROM rule_property rp JOIN property p ON p.id = rp.property_id WHERE rp.rule_id = ?`, [r.id]);
	const algebras = useQuery<Candidate>(`
		SELECT a.slug, a.symbol, a.parameters,
			(SELECT group_concat(slug, ' ') FROM (SELECT o.slug FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id ORDER BY ao.position)) AS operations
		FROM algebra a WHERE a.kind = ? ORDER BY a.id`, [kind]);
	const facts = useQuery<{ algebra: string; property: string; status: Status }>(`
		SELECT a.slug AS algebra, p.slug AS property, x.status FROM assertion x JOIN algebra a ON a.id = x.algebra_id JOIN property p ON p.id = x.property_id
		WHERE p.id IN (SELECT property_id FROM rule_property WHERE rule_id = ?) OR p.slug = 'closed'`, [r.id]);
	// which rules go the other way
	const others = useQuery<{ slug: string; text: string }>("SELECT slug, text FROM rule WHERE kind = ?", [kind]);
	const used = useQuery<{ algebra: string; symbol: string; property: string; name: string; status: Status }>(`
		SELECT a.slug AS algebra, a.symbol, p.slug AS property, p.name, x.status FROM derivation d
		JOIN assertion x ON x.algebra_id = d.algebra_id AND x.property_id = d.property_id
		JOIN algebra a ON a.id = d.algebra_id JOIN property p ON p.id = d.property_id WHERE d.rule_id = ? ORDER BY a.id, p.id`, [r.id], "all");
	const statement = useMemo(() => read(r.text), [r.text]);
	const evaluation = useMemo(() => algebras && facts && new Evaluation(kind, statement, algebras, facts, origin === "theorem"), [algebras, facts, statement]);
	const { premises, conclusion, any } = statement;
	const about = ({ slug }: Literal) => properties?.find((p) => p.slug === slug);
	const says = (x: Literal) => <Rule text={x.text} kind={kind} />;
	const theorem = origin === "theorem";
	const back = theorem && premises.length === 1 ? others?.find((o) => o.text === `${conclusion.text} => ${premises[0].text}`) : undefined;
	const converse = theorem ? evaluation?.converse() : [];
	return (
		<main>
			<div className="title">
				<h1 className="rule"><Rule text={r.text} kind={kind} /></h1>
				<p className="hint">{theorem ? "A theorem about" : "The definition of a property of"} {KINDS[kind].plural.toLowerCase()}.</p>
			</div>
			<div className="definition">
				<table className="parts">
					<tbody>
						{[...premises, conclusion].map((x, i) => {
							const p = about(x), last = i === premises.length;
							return (
								<tr key={i} className={last ? "last" : ""}>
									<th scope="row">{last ? (theorem ? "then" : "=") : i === 0 ? (theorem ? "if" : any ? "any of" : "all of") : theorem ? "and" : ""} {says(x)}</th>
									<td className="math">{p?.definition && <>{p.variables && <span className="hint">∀ {indices(p.variables)}: </span>}{indices(p.definition)}</>}</td>
								</tr>
							);
						})}
					</tbody>
				</table>
			</div>
			{theorem && kind !== "endorelation" && <p className="hint">It is about operations that are defined everywhere.</p>}
			{r.source && (
				<section>
					<h2>Proof</h2>
					<Code source={r.source} language="lean" />
					{r.path && <p className="links"><a href={sourceUrl(r.path, r.line)}>{r.path}</a></p>}
				</section>
			)}
			{!evaluation ? <Loading /> : <>
				{(() => {
					const list = evaluation.examples();
					return <section><h2>Examples <span className="count">{list.length}</span></h2>{list.length ? <Algebras list={list} property={conclusion.positions.length ? undefined : conclusion.slug} /> : <p>None is known to have all of this.</p>}</section>;
				})()}
				{premises.length > 1 && !any && (
					<section>
						<h2>{theorem ? "Without one of the conditions" : "All but one"}</h2>
						<p>{theorem ? "Algebras with all the other conditions, where the conclusion fails: it cannot be left out." : "Algebras that only lack one of the parts."}</p>
						{premises.map((x, i) => {
							const list = evaluation.without(x);
							return <div key={i}><h3>Without “{says(x)}” <span className="count">{list.length}</span></h3>{list.length ? <Algebras list={list} /> : <p>{theorem ? "None here. That does not say whether this condition is needed." : "None here."}</p>}</div>;
						})}
					</section>
				)}
				{theorem && (
					<section>
						<h2>The other way round</h2>
						{back ? <p>It is <a href={href(`rule/${kind}/${back.slug}`)}>a theorem too</a>: both say the same.</p>
							: converse!.length ? <><p>“{says(conclusion)}” does not imply {premises.length > 1 ? "all of the conditions" : <>“{says(premises[0])}”</>}. It holds, but {premises.length > 1 ? "one of them" : "that"} does not, for:</p><Algebras list={converse!} /></>
							: <p>No algebra here shows that it is false.</p>}
					</section>
				)}
			</>}
			{r.uses > 0 && (
				<section>
					<h2>What follows from it here <span className="count">{r.uses}</span></h2>
					{!used ? <Loading /> : <Few items={used}>{(x) => <li key={`${x.algebra} ${x.property}`}><a href={algebraHref(x.algebra, x.property)}><Mark status={x.status} /> <Sym>{x.symbol}</Sym> <span className="what">{x.name}</span></a></li>}</Few>}
				</section>
			)}
		</main>
	);
}
