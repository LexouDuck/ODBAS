import { useQuery } from "../db";
import { ALIASES, KINDS, LANGUAGE, sourceUrl, type Algebra, type Assertion, type Kind, type Language, type Property } from "../model";
import { SeeAlso } from "../seealso";
import { algebraHref, article, Aliases, Code, Definition, indices, Loading, Mark, Missing, PropertyLink, Rule, Sym, Wikipedia } from "../ui";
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

type Listed = Details & { holds: number; fails: number };

const COLUMNS: Record<string, Column<Listed>> = {
	name: { title: "Property", value: (p) => p.name },
	definition: { title: "Definition", value: (p) => p.definition },
	holds: { title: "Holds", value: (p) => p.holds, largest: true },
	fails: { title: "Fails", value: (p) => p.fails, largest: true },
};

export function PropertiesPage({ kind }: { kind: Kind }) {
	const rows = useQuery<Listed>(
		`SELECT p.id, p.slug, p.name, p.kind, ${ALIASES}, p.definition, p.variables,
			(SELECT count(*) FROM assertion x WHERE x.property_id = p.id AND x.status = 'holds') AS holds,
			(SELECT count(*) FROM assertion x WHERE x.property_id = p.id AND x.status IN ('fails', 'partial')) AS fails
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
								<td><PropertyLink {...p} /> <Aliases names={p.aliases} /></td><td><Sym>{p.variables && <span className="hint">∀ {p.variables}: </span>}{p.definition}</Sym></td><td>{p.holds}</td><td>{p.fails}</td>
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
	const aliases = useQuery<{ value: string }>("SELECT value FROM alias WHERE property_id = ?", [p.id]);
	const formal = useQuery<{ language: Language; source: string; path: string; partial: number }>(
		"SELECT language, source, path, partial FROM property_definition WHERE property_id = ? ORDER BY partial, language = 'lean' DESC", [p.id]);
	const rules = useQuery<{ id: number; kind: Kind; text: string; origin: string; path: string | null; line: number | null }>(
		`SELECT DISTINCT r.id, r.kind, r.text, r.origin, r.path, r.line FROM rule_property rp JOIN rule r ON r.id = rp.rule_id
		 WHERE rp.property_id = ? ORDER BY r.origin, r.id`, [p.id]);
	const algebras = useQuery<Algebra & Assertion>(
		`SELECT a.id, a.slug, a.symbol, a.kind, x.status, x.evidence, x.detail FROM assertion x JOIN algebra a ON a.id = x.algebra_id
		 WHERE x.property_id = ? ORDER BY a.id`, [p.id]);
	const groups: [string, string[]][] = [["Holds for", ["holds"]], ["Fails for", ["fails", "partial"]]];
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
						{rules.map((r) => <li key={r.id}><Rule {...r} here={`${p.kind}/${p.slug}`} />{r.path && <> (<a href={sourceUrl(r.path, r.line)}>proof</a>)</>}</li>)}
					</ul>
				</section>
			)}
			{groups.map(([title, statuses]) => {
				const group = algebras?.filter((a) => statuses.includes(a.status));
				return (
					<section key={title}>
						<h2>{title} <span className="count">{group?.length}</span></h2>
						{!group ? <Loading /> : (
							<ul className="algebras">
								{group.map((a) => (
									<li key={a.id}><a href={algebraHref(a.slug, p.slug)} title={a.detail ?? undefined}><Mark {...a} /> <Sym>{a.symbol}</Sym></a></li>
								))}
							</ul>
						)}
					</section>
				);
			})}
			{formal && formal.length > 0 && (
				<section>
					<h2>In proofs</h2>
					{formal.map((f) => <div key={f.path}><h3><a href={sourceUrl(f.path)}>{LANGUAGE[f.language]}</a>{f.partial > 0 && ", for an operation that is not defined everywhere"}</h3><Code source={f.source} language={f.language} /></div>)}
				</section>
			)}
			<SeeAlso type="property" id={p.id} kind={p.kind} />
		</main>
	);
}
