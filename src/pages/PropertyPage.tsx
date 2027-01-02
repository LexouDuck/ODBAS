import { useQuery } from "../db";
import { ALIASES, KINDS, LANGUAGE, sourceUrl, STATUS, STATUSES, type Algebra, type Assertion, type Kind, type Language, type Property, type Status } from "../model";
import { href } from "../router";
import { SeeAlso } from "../seealso";
import { algebraHref, article, Aliases, Code, Definition, Folded, indices, Loading, Mark, Missing, PropertyLink, Rule, Sym, Wikipedia } from "../ui";
import { KindTabs } from "./TablePage";
import { useSorted, type Column } from "../sort";

interface Details extends Property {
	description: string | null;
	definition: string | null;
	variables: string | null;
	context: string | null;
	wikipedia: string | null;
	requires: string | null;
	note: string | null;
}

interface Formal {
	language: Language;
	source: string;
	path: string;
	partial: number;
	near_miss: "" | "except" | "not-unique" | "where-defined";
}

/** What a definition says, when it is not that the property holds. */
const NEAR_MISS = {
	"": "",
	except: "It holds for all but one element",
	"not-unique": "It holds but for the uniqueness",
	"where-defined": "It holds where the operation is defined",
};
function variant({ partial, near_miss }: Formal): string {
	if (!partial || near_miss === "where-defined") return NEAR_MISS[near_miss];
	const partly = "or an operation that is not defined everywhere";
	return near_miss ? `${NEAR_MISS[near_miss]}, f${partly}` : `F${partly}`;
}

/** Of these, one wants to know for which element they hold, or don't. */
const DETAILED = new Set<Status>(["holds", "where-defined", "nearly"]);

type Listed = Details & { holds: number; nearly: number; fails: number };

const COLUMNS: Record<string, Column<Listed>> = {
	name:       { title: "Property",   value: (p) => p.name },
	definition: { title: "Definition", value: (p) => p.definition },
	holds:      { title: "Holds",      value: (p) => p.holds, largest: true },
	nearly:     { title: "Nearly",     value: (p) => p.nearly, largest: true },
	fails:      { title: "Fails",      value: (p) => p.fails, largest: true },
};

export function PropertiesPage({ kind }: { kind: Kind }) {
	const rows = useQuery<Listed>(`
		SELECT p.id, p.slug, p.name, p.kind, ${ALIASES}, p.definition, p.variables,
			(SELECT count(*) FROM assertion x WHERE x.property_id = p.id AND x.status IN ('holds', 'where-defined')) AS holds,
			(SELECT count(*) FROM assertion x WHERE x.property_id = p.id AND x.status = 'nearly') AS nearly,
			(SELECT count(*) FROM assertion x WHERE x.property_id = p.id AND x.status = 'fails') AS fails
		FROM property p WHERE p.kind = ? ORDER BY p.id`, [kind]);
	const { sorted, head } = useSorted(rows, COLUMNS);
	if (!(kind in KINDS)) return <Missing what={`kind “${kind}”`} />;
	return (
		<main>
			<KindTabs page="properties" kind={kind} />
			{!sorted ? <Loading /> : (
				<table className="list">
					<thead><tr>{Object.keys(COLUMNS).map(head)}</tr></thead>
					<tbody>
						{sorted.map((p) => (
							<tr key={p.id}>
								<td><PropertyLink {...p} /> <Aliases names={p.aliases} /></td><td><Sym>{p.variables && <span className="hint">∀ {p.variables}: </span>}{p.definition}</Sym></td><td>{p.holds}</td><td>{p.nearly}</td><td>{p.fails}</td>
							</tr>
						))}
					</tbody>
				</table>
			)}
		</main>
	);
}

export function PropertyPage({ kind, slug }: { kind: Kind; slug: string }) {
	const found = useQuery<Details>("SELECT * FROM property WHERE kind = ? AND slug = ?", [kind, slug]);
	if (!found) return <main><Loading /></main>;
	if (!found[0]) return <Missing what={`property “${slug}”`} />;
	return <PropertyDetails p={found[0]} />;
}

function PropertyDetails({ p }: { p: Details }) {
	const aliases = useQuery<{ value: string }>(`
		SELECT value FROM alias WHERE property_id = ?`, [p.id]);
	const formal = useQuery<Formal>(`
		SELECT language, source, path, partial, near_miss FROM property_definition WHERE property_id = ? ORDER BY language = 'lean' DESC, language = 'rocq' DESC, near_miss, partial`, [p.id]);
	const rules = useQuery<{ id: number; kind: Kind; slug: string; text: string; origin: string }>(`
		SELECT DISTINCT r.id, r.kind, r.slug, r.text, r.origin FROM rule_property rp JOIN rule r ON r.id = rp.rule_id
		WHERE rp.property_id = ? ORDER BY r.origin, r.id`, [p.id]);
	const algebras = useQuery<Algebra & Assertion>(`
		SELECT a.id, a.slug, a.symbol, a.kind, x.status, x.evidence, x.detail FROM assertion x JOIN algebra a ON a.id = x.algebra_id
		WHERE x.property_id = ? ORDER BY a.id`, [p.id]);
	return (
		<main>
			<div className="title">
				<h1>{p.name}</h1>
				<p className="hint">
					A property of {article(KINDS[p.kind].name)}.
					{aliases && aliases.length > 0 && <> Other names: {aliases.map((a) => a.value).join(", ")}.</>}
				</p>
				{p.description && <p className="lead">{indices(p.description)}</p>}
			</div>
			{p.definition && <Definition {...p} definition={p.definition} />}
			{p.requires && <p>It requires: <Rule text={p.requires} kind={p.kind} />.</p>}
			{p.note && <p className="hint">{indices(p.note)}</p>}
			<p className="links"><Wikipedia title={p.wikipedia} /></p>
			{rules && rules.length > 0 && (
				<section>
					<h2>Relations to other properties</h2>
					<ul className="rules">
						{rules.map((r) => <li key={r.id}><Rule {...r} here={`${p.kind}/${p.slug}`} /> (<a href={href(`rule/${r.kind}/${r.slug}`)}>{r.origin === "theorem" ? "proof" : "definition"}</a>)</li>)}
					</ul>
				</section>
			)}
			{!algebras ? <Loading /> : STATUSES.map((status) => {
				const group = algebras.filter((a) => a.status === status);
				return group.length > 0 && (
					<section key={status}>
						<h2>{STATUS[status].title} <span className="count">{group.length}</span></h2>
						<ul className="algebras">
							{group.map((a) => (
								<li key={a.id}><a href={algebraHref(a.slug, p.slug)} title={a.detail ?? undefined}><Mark {...a} /> <Sym>{a.symbol}</Sym></a>{DETAILED.has(status) && a.detail && <span className="hint"> <Sym>{a.detail}</Sym></span>}</li>
							))}
						</ul>
					</section>
				);
			})}
			{formal && formal.length > 0 && (
				<section>
					<h2>Definitions</h2>
					{[...new Set(formal.map((f) => f.language))].map((language) => {
						const list = formal.filter((f) => f.language === language);
						return (
							<Folded key={language} title={LANGUAGE[language]} count={list.length}>
								{list.map((f) => (
									<div key={f.near_miss + f.partial} className="written">
										{(f.near_miss || f.partial > 0) && <h3>{variant(f)}</h3>}
										<Code source={f.source} language={language} />
										<p className="links"><a href={sourceUrl(f.path)}>{f.path}</a></p>
									</div>
								))}
							</Folded>
						);
					})}
				</section>
			)}
			<SeeAlso type="property" id={p.id} slug={p.slug} kind={p.kind} />
		</main>
	);
}
