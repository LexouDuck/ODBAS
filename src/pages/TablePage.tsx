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

export function TablePage(props: { kind: Kind; only: string | null }) {
	return <main className="full"><Table {...props} /></main>;
}

export function Table({ kind, only }: { kind: Kind; only: string | null }) {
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

	const chosen = new Set(only?.split(",").filter(Boolean));
	const structures = [...new Map(columns.map((c) => [c.structure, c])).values()]
		.map((c) => ({ ...c, known: columns.filter((x) => x.structure === c.structure).some((x) => x.known > 1) }));
	const shown = columns.filter((c) => (chosen.size ? chosen.has(c.structure) : c.known > 1));
	const groups = structures.map((s) => ({ ...s, size: shown.filter((c) => c.structure === s.structure).length })).filter((g) => g.size);
	const usedRows = rows.filter((r) => chosen.size || shown.some((c) => lookup.has(c.id * 10000 + r.id)));
	const toggled = (slug: string) => {
		const next = new Set(chosen);
		if (!next.delete(slug)) next.add(slug);
		return [...next].join(",");
	};
	// "group", "monoid"… close the list: a line sets them apart from the properties they are made of
	const firstNamed = usedRows.findLastIndex((r) => !r.composite) + 1;
	const starts = new Set(groups.map((g) => shown.find((c) => c.structure === g.structure)!.id));

	return (
		<>
			<KindTabs page="table" kind={kind} />
			<div className="tools">
				<div className="chips" role="group" aria-label="Structures to show">
					{structures.map((s) => (
						<a key={s.structure} href={href(`table/${kind}`, { on: toggled(s.structure) })} aria-current={chosen.has(s.structure) || undefined}
							className={s.known ? "" : "blank"} title={s.structure_name + (s.known ? "" : " (nothing known yet)")}><Sym>{s.structure_symbol}</Sym></a>
					))}
					{chosen.size > 0 && <a className="clear" href={href(`table/${kind}`)}>Show all</a>}
				</div>
				<Legend />
			</div>
			<div className="matrix" tabIndex={0} role="region" aria-label="Properties by algebra">
				<style ref={column} />
				<table onPointerOver={highlight} onPointerLeave={highlight}>
					<thead>
						<tr>
							<th rowSpan={2} className="corner" />
							{groups.map((g) => (
								<th key={g.structure} colSpan={g.size} scope="colgroup" className="start">
									<a href={href(`structure/${g.structure}`)} title={g.structure_name}><Sym>{g.structure_symbol}</Sym></a>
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
