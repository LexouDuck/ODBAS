import { useMemo, useRef, type PointerEvent } from "react";
import { useQuery } from "../db";
import { ALIASES, KINDS, type Evidence, type Kind, type Status } from "../model";
import { href } from "../router";
import { algebraHref, Aliases, Loading, Mark, Missing, PropertyLink, spoken, Sym } from "../ui";
import { plain } from "../notation";

interface Column {
	id: number;
	slug: string;
	structure: string;
	structure_symbol: string;
	structure_name: string;
	signs: string;
	names: string;
	known: number;
}
/** Something to filter the columns by. */
interface Choice {
	slug: string;
	symbol: string;
	name: string;
}
interface Row {
	id: number;
	slug: string;
	name: string;
	aliases: string | null;
	definition: string | null;
	variables: string | null;
	composite: number; }
interface Cell
{
	algebra_id: number;
	property_id: number;
	status: Status;
	evidence: Evidence;
	detail: string | null;
}

export function KindTabs({ page, kind, kinds = Object.keys(KINDS) as Kind[] }: { page: string; kind: Kind; kinds?: Kind[] }) {
	return (
		<nav className="kinds" aria-label="Kinds of operation">
			{kinds.map((k) => (
				<a key={k} href={href(`${page}/${k}`)} aria-current={k === kind ? "page" : undefined}>
					<Sym>{KINDS[k].shape}</Sym> {KINDS[k].plural}
				</a>
			))}
		</nav>
	);
}

export function Legend() {
	return (
		<ul className="legend">
			<li><Mark status="holds" evidence="proved" /> holds</li>
			<li><Mark status="fails" evidence="proved" /> fails</li>
			<li><Mark status="partial" evidence="proved" /> holds on a part only</li>
			<li><Mark status="holds" evidence="claimed" /><Mark status="fails" evidence="claimed" /> thin: no checked proof yet</li>
		</ul>
	);
}

/** One line of filters. What has no column among the other filters' choices is dimmed. */
function Chips({ label, choices, chosen, available, known, link }: {
	label: string;
	choices: Choice[];
	chosen: Set<string>;
	available: Set<string>;
	known: Set<string>;
	link: (chosen: Set<string>) => string;
}) {
	const toggled = (slug: string) => {
		const next = new Set(chosen);
		if (!next.delete(slug)) next.add(slug);
		return next;
	};
	return (
		<div className="filter" role="group" aria-label={`${label} to show`}>
			<div className="label">{label} {chosen.size > 0 && <a href={link(new Set())}>Show all</a>}</div>
			<div className="chips">
				{choices.map(({ slug, symbol, name }) => available.has(slug) || chosen.has(slug)
					? <a key={slug} href={link(toggled(slug))} aria-current={chosen.has(slug) || undefined}
						className={!available.has(slug) ? "off" : known.has(slug) ? "" : "blank"}
						title={name + (!available.has(slug) ? " (not with the other filters)" : known.has(slug) ? "" : " (next to nothing known yet)")}><Sym>{symbol}</Sym></a>
					: <span key={slug} className="off" title={`${name} (not with the other filters)`}><Sym>{symbol}</Sym></span>)}
			</div>
		</div>
	);
}

interface Filters {
	/** Slugs, with commas in between. */
	structures?: string | null;
	operations?: string | null;
}

export function TablePage(props: { kind: Kind } & Filters) {
	return <main className="full"><Table {...props} /></main>;
}

export function Table({ kind, structures: ofStructures, operations: ofOperations }: { kind: Kind } & Filters) {
	// partial magma holds of everything, so an algebra with a single known property has none
	const columns = useQuery<Column>(
		`SELECT a.id, a.slug, s.slug AS structure, s.symbol AS structure_symbol, s.name AS structure_name,
			(SELECT group_concat(o.symbol, ' ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) AS signs,
			(SELECT group_concat(o.name, ' and ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) AS names,
			(SELECT count(*) FROM assertion x WHERE x.algebra_id = a.id) AS known
		 FROM algebra a JOIN structure s ON s.id = a.structure_id WHERE a.kind = ? ORDER BY a.id`, [kind]);
	const rows = useQuery<Row>(`SELECT p.id, p.slug, p.name, ${ALIASES}, p.definition, p.variables, p.composite FROM property p WHERE p.kind = ? ORDER BY p.id`, [kind]);
	const cells = useQuery<Cell>(
		`SELECT algebra_id, property_id, status, evidence, detail FROM assertion
		 WHERE algebra_id BETWEEN (SELECT min(id) FROM algebra WHERE kind = ?1) AND (SELECT max(id) FROM algebra WHERE kind = ?1)`, [kind]);
	const column = useRef<HTMLStyleElement>(null);
	// CSS can highlight the row under the pointer, but not the column. This writes the rule for
	// it, rather than keep the column in the state, so that the table is not drawn again.
	const highlight = (event: PointerEvent) => {
		const cell = (event.target as Element).closest<HTMLTableCellElement>("tbody td, thead tr:last-child th");
		// the rows of the body start with a cell that the second row of the head does not have
		const index = !cell ? 0 : cell.cellIndex + (cell.tagName === "TD" ? 0 : 1);
		const rule = `.matrix tbody tr > :nth-child(${index + 1}), .matrix thead tr:last-child > :nth-child(${index}) { background: var(--tint); }`;
		if (column.current) column.current.textContent = index ? rule : "";
	};
	const lookup = useMemo(() => new Map(cells?.map((c) => [c.algebra_id * 10000 + c.property_id, c])), [cells]);

	if (!(kind in KINDS)) return <Missing what={`kind “${kind}”`} />;
	if (!columns || !rows || !cells) return <><KindTabs page="table" kind={kind} /><Loading /></>;

	const listed = (slugs?: string | null) => new Set(slugs?.split(",").filter(Boolean));
	const chosen = { structures: listed(ofStructures), operations: listed(ofOperations) };
	const link = (next: Partial<typeof chosen>) => {
		const { structures, operations } = { ...chosen, ...next };
		return href(`table/${kind}`, { ...structures.size && { on: [...structures].join() }, ...operations.size && { op: [...operations].join() } });
	};
	const operationOf = (c: Column) => c.slug.split("/")[2]; // "add", or "add-mul" for a pair
	const structures = [...new Map(columns.map((c) => [c.structure, { slug: c.structure, symbol: c.structure_symbol, name: c.structure_name }])).values()];
	const operations = [...new Map(columns.map((c) => [operationOf(c), { slug: operationOf(c), symbol: c.signs, name: c.names }])).values()];
	// each line of filters depends on what is chosen in the other one
	const onStructures = columns.filter((c) => !chosen.structures.size || chosen.structures.has(c.structure));
	const withOperations = columns.filter((c) => !chosen.operations.size || chosen.operations.has(operationOf(c)));
	const slugs = (among: Column[], slug: (c: Column) => string) => ({
		available: new Set(among.map(slug)),
		known: new Set(among.filter((c) => c.known > 1).map(slug)),
	});
	const filtered = chosen.structures.size + chosen.operations.size > 0;
	const shown = onStructures.filter((c) => withOperations.includes(c) && (filtered || c.known > 1));
	const groups = structures.map((s) => ({ ...s, size: shown.filter((c) => c.structure === s.slug).length })).filter((g) => g.size);
	const usedRows = rows.filter((r) => filtered || shown.some((c) => lookup.has(c.id * 10000 + r.id)));
	// "group", "monoid"… close the list: a line sets them apart from the properties they are made of
	const firstNamed = usedRows.findLastIndex((r) => !r.composite) + 1;
	const starts = new Set(groups.map((g) => shown.find((c) => c.structure === g.slug)!.id));

	return (
		<>
			<KindTabs page="table" kind={kind} />
			<div className="tools">
				<Chips label="Structures" choices={structures} chosen={chosen.structures} {...slugs(withOperations, (c) => c.structure)} link={(structures) => link({ structures })} />
				<Chips label="Operations" choices={operations} chosen={chosen.operations} {...slugs(onStructures, operationOf)} link={(operations) => link({ operations })} />
				<Legend />
			</div>
			{shown.length === 0 && <p>None of these operations are on these structures. <a href={link({ structures: new Set(), operations: new Set() })}>Show all</a></p>}
			<div className="matrix" tabIndex={0} role="region" aria-label="Properties by algebra">
				<style ref={column} />
				<table onPointerOver={highlight} onPointerLeave={highlight}>
					<thead>
						<tr>
							<th rowSpan={2} className="corner" />
							{groups.map((g) => (
								<th key={g.slug} colSpan={g.size} scope="colgroup" className="start">
									<a href={href(`structure/${g.slug}`)} title={g.name}><Sym>{g.symbol}</Sym></a>
								</th>
							))}
						</tr>
						<tr>
							{shown.map((c) => (
								<th key={c.id} scope="col" className={starts.has(c.id) ? "start" : ""}>
									<a href={algebraHref(c.slug)} title={c.names}><Sym>{c.signs}</Sym></a>
								</th>
							))}
						</tr>
					</thead>
					<tbody>
						{usedRows.map((r, i) => (
							<tr key={r.id} className={i === firstNamed && i > 0 ? "first-named" : ""}>
								<th scope="row"><PropertyLink kind={kind} slug={r.slug} name={r.name} title={spoken(r)} /> <Aliases names={r.aliases} /></th>
								{shown.map((c) => {
									const cell = lookup.get(c.id * 10000 + r.id);
									return (
										<td key={c.id} className={starts.has(c.id) ? "start" : ""}>
											{cell && (
												<a href={algebraHref(c.slug, r.slug)} title={`${plain(`(${c.structure_symbol}, ${c.signs})`)} ${r.name}: ${cell.status}${cell.detail ? `, ${cell.detail}` : ""} (${cell.evidence})`}>
													<Mark {...cell} />
												</a>
											)}
										</td>
									);
								})}
							</tr>
						))}
					</tbody>
				</table>
			</div>
		</>
	);
}
