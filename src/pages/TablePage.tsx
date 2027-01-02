import { useEffect, useMemo, useRef, useState, type MouseEvent, type PointerEvent, type ReactNode } from "react";
import { useQuery } from "../db";
import { ALIASES, KINDS, STATUS, STATUSES, type Kind, type Status } from "../model";
import { href, replace } from "../router";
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
	/** Where its operations are in the catalogue. */
	rank: string;
	/** Which groups its structure and its first operation are in. */
	structure_group: number;
	operation_group: number;
	known: number;
}
/** Something to filter the columns by. */
interface Choice {
	slug: string;
	symbol: string;
	name: string;
	group: number;
}
interface Row {
	id: number;
	slug: string;
	name: string;
	aliases: string | null;
	definition: string | null;
	variables: string | null;
	composite: number;
}
interface Cell {
	algebra_id: number;
	property_id: number;
	status: Status;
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
			{STATUSES.map((status) => <li key={status} title={STATUS[status].meaning}><Mark status={status} /> {STATUS[status].name}</li>)}
			<li title="This database has no proof yet, one way or the other.">empty: not proved yet</li>
		</ul>
	);
}

/** What a cell can say: with "none", that there is no proof yet. */
type Answer = Status | "none";
const ANSWERS: Answer[] = [...STATUSES, "none"];
const nameOf = (answer: Answer) => answer === "none" ? "not proved yet" : STATUS[answer].name;

/** At the start of a row: which answer the columns must have there. Each click goes to the next one. */
function RowFilter({ name, answer, go }: { name: string; answer?: Answer; go: (back: boolean) => void }) {
	const says = answer ? `${name}: ${nameOf(answer)}. Click for the next answer` : `Keep the columns with a given answer for “${name}”`;
	return (
		<button type="button" className="row-filter" aria-pressed={!!answer} aria-label={says} title={says} onClick={(event: MouseEvent) => go(event.shiftKey)}>
			{answer ? <Mark status={answer === "none" ? null : answer} /> : <Funnel />}
		</button>
	);
}
const Funnel = () => <svg className="funnel" viewBox="0 0 16 16" aria-hidden><path d="M2.5 3.5h11L9.5 8.5v4l-3-1.5v-2.5z" /></svg>;

/** Also at the start of a row: keeps it under the head of the table, whatever the text filter says. */
function Pin({ name, pinned, go }: { name: string; pinned: boolean; go: () => void }) {
	const says = pinned ? `Unpin “${name}”` : `Pin “${name}”: it stays in view, at the top of the table`;
	return (
		<button type="button" className="row-pin" aria-pressed={pinned} aria-label={says} title={says} onClick={go}>
			<svg viewBox="0 0 16 16" aria-hidden><path d="M5.5 2.5h5M6.5 2.5v4L4 9.5h8L9.5 6.5v-4M8 9.5v4.5" /></svg>
		</button>
	);
}

/** Which rows a text asks for: those with all its words, in their name or in one of their other names. With
 *  commas, there are several such texts: "left, commut" has the rows about the left and about commuting. */
function wording(text: string): (r: Row) => boolean {
	const simple = (x: string) => x.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f'’-]/g, "");
	const asked = text.split(",").map((part) => simple(part).split(/\s+/).filter(Boolean)).filter((words) => words.length);
	if (!asked.length) return () => true;
	return (r) => {
		const names = `${simple(r.name)} ${simple(r.slug)} ${simple(r.aliases ?? "")}`;
		return asked.some((words) => words.every((word) => names.includes(word)));
	};
}

/** What is typed shows at once. The table follows when the typing stops for a moment, as it takes longer. */
function RowSearch({ text, go }: { text: string; go: (text: string) => void }) {
	const [typed, setTyped] = useState(text);
	const sent = useRef(text);
	useEffect(() => {
		// the address changed from elsewhere, as with "Show all"
		if (text !== sent.current) { sent.current = text; setTyped(text); }
	}, [text]);
	useEffect(() => {
		if (typed === sent.current) return;
		const timer = setTimeout(() => { sent.current = typed; go(typed); }, 150);
		return () => clearTimeout(timer);
	}, [typed]);
	return <input type="search" placeholder="Filter the rows" aria-label="Filter the rows by the names of the properties" title="Keeps the properties with these words in one of their names, and those that are pinned. With commas, the ones with any of several texts: “left, commut”" value={typed} onChange={(event) => setTyped(event.target.value)} />;
}

// The usual height of a row and the least width of a column, in pixels.
const ROW = 26, COLUMN = 28;

/** A row of the body. The table has some 20 000 cells, that take seconds to draw on a phone, so each row gets
 *  its own when it comes near the screen, and then keeps them. `width` is how many there will be. */
function Line({ index, className, head, width, cells }: { index: number; className: string; head: ReactNode; width: number; cells: () => ReactNode[] }) {
	const row = useRef<HTMLTableRowElement>(null);
	const [drawn, setDrawn] = useState(() => index * ROW < window.innerHeight);
	useEffect(() => {
		if (drawn) return;
		const observer = new IntersectionObserver((seen) => { if (seen.some((x) => x.isIntersecting)) setDrawn(true); },
			{ root: row.current!.closest(".matrix"), rootMargin: `${20 * ROW}px 0px` });
		observer.observe(row.current!);
		return () => observer.disconnect();
	}, [drawn]);
	const own = drawn ? cells() : [];
	return <tr ref={row} className={className}><th scope="row">{head}</th>{own}{own.length < width && <td colSpan={width - own.length} />}</tr>;
}

/** Cuts a list where the group changes. */
function grouped(choices: Choice[]): Choice[][] {
	const groups: Choice[][] = [];
	for (const choice of choices) {
		if (groups.at(-1)?.[0].group === choice.group) groups.at(-1)!.push(choice);
		else groups.push([choice]);
	}
	return groups;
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
				{grouped(choices).map((group) => <div key={group[0].slug} className="group">{group.map(({ slug, symbol, name }) => available.has(slug) || chosen.has(slug)
					? <a key={slug} href={link(toggled(slug))} aria-current={chosen.has(slug) || undefined}
						className={!available.has(slug) ? "off" : known.has(slug) ? "" : "blank"}
						title={name + (!available.has(slug) ? " (not with the other filters)" : known.has(slug) ? "" : " (next to nothing known yet)")}><Sym>{symbol}</Sym></a>
					: <span key={slug} className="off" title={`${name} (not with the other filters)`}><Sym>{symbol}</Sym></span>)}</div>)}
			</div>
		</div>
	);
}

interface Filters {
	/** Slugs, with commas in between. */
	structures?: string | null;
	operations?: string | null;
	/** Slugs of properties, each with the answer that is asked for: "associative.holds,commutative.fails". */
	answers?: string | null;
	/** Words that the names of the properties must have. */
	text?: string | null;
	/** Slugs of the properties that are shown in any case. */
	pins?: string | null;
}

export function TablePage(props: { kind: Kind } & Filters) {
	return <main className="full"><Table {...props} /></main>;
}

function Table({ kind, structures: ofStructures, operations: ofOperations, answers: ofProperties, text: ofText, pins: ofPins }: { kind: Kind } & Filters) {
	// partial magma holds of everything, so an algebra with a single known property has none
	const columns = useQuery<Column>(`
		SELECT a.id, a.slug, s.slug AS structure, s.symbol AS structure_symbol, s.name AS structure_name,
			(SELECT group_concat(o.symbol, ' ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) AS signs,
			(SELECT group_concat(o.name, ' and ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) AS names,
			(SELECT group_concat(printf('%04d', operation_id), ' ') FROM algebra_operation WHERE algebra_id = a.id) AS rank,
			s.grouping AS structure_group, (SELECT o.grouping FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id AND ao.position = 1) AS operation_group,
			(SELECT count(*) FROM assertion x WHERE x.algebra_id = a.id) AS known
		FROM algebra a JOIN structure s ON s.id = a.structure_id WHERE a.kind = ? ORDER BY a.id`, [kind]);
	const rows = useQuery<Row>(`
		SELECT p.id, p.slug, p.name, ${ALIASES}, p.definition, p.variables, p.composite FROM property p WHERE p.kind = ? ORDER BY p.id`, [kind]);
	const cells = useQuery<Cell>(`
		SELECT algebra_id, property_id, status, detail FROM assertion
		WHERE algebra_id BETWEEN (SELECT min(id) FROM algebra WHERE kind = ?1) AND (SELECT max(id) FROM algebra WHERE kind = ?1)`, [kind]);
	const matrix = useRef<HTMLDivElement>(null);
	// likewise, the columns are drawn up to a page further than what has been on the screen
	const [reach, setReach] = useState(() => Math.ceil(window.innerWidth * 1.5 / COLUMN));
	const extend = () => {
		const { scrollLeft = 0, clientWidth = 0 } = matrix.current ?? {};
		const needed = Math.ceil((scrollLeft + clientWidth * 1.5) / COLUMN);
		if (needed > reach) setReach(needed + 20);
	};
	useEffect(() => {
		window.addEventListener("resize", extend);
		return () => window.removeEventListener("resize", extend);
	});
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
	// Only written for the cell under the pointer: for all of them, it would take longer than the rest
	// of the table.
	const explain = (event: PointerEvent, shown: Column[], lists: Row[][]) => {
		const link = (event.target as Element).closest<HTMLAnchorElement>("tbody td a");
		if (!link || link.title) return;
		const cell = link.closest("td")!;
		const row = cell.parentElement as HTMLTableRowElement;
		const c = shown[cell.cellIndex - 1], r = lists[row.closest("tbody")!.className === "pinned" ? 0 : 1][row.sectionRowIndex];
		const { status, detail } = lookup.get(c.id * 10000 + r.id)!;
		const formula = spoken(r, { kind, structure: c.structure_symbol, operations: c.signs.split(" ") });
		link.title = `${plain(`(${c.structure_symbol}, ${c.signs})`)} ${r.name}: ${STATUS[status].name}${detail ? `, ${plain(detail)}` : ""}${formula ? `\n${formula}` : ""}`;
	};
	const lookup = useMemo(() => new Map(cells?.map((c) => [c.algebra_id * 10000 + c.property_id, c])), [cells]);

	if (!(kind in KINDS)) return <Missing what={`kind “${kind}”`} />;
	if (!columns || !rows || !cells) return <><KindTabs page="table" kind={kind} /><Loading /></>;

	const listed = (slugs?: string | null) => new Set(slugs?.split(",").filter(Boolean));
	const ids = new Map(rows.map((r) => [r.slug, r.id]));
	const chosen = {
		structures: listed(ofStructures),
		operations: listed(ofOperations),
		answers: new Map([...listed(ofProperties)].map((x) => x.split(".") as [string, Answer]).filter(([slug, answer]) => ids.has(slug) && ANSWERS.includes(answer))),
		text: ofText ?? "",
		pins: new Set([...listed(ofPins)].filter((slug) => ids.has(slug))),
	};
	const address = (next: Partial<typeof chosen>): [string, Record<string, string>] => {
		const { structures, operations, answers, text, pins } = { ...chosen, ...next };
		return [`table/${kind}`, { on: [...structures].join(), op: [...operations].join(), with: [...answers].map((x) => x.join(".")).join(), rows: text, pin: [...pins].join() }];
	};
	const link = (next: Partial<typeof chosen>) => href(...address(next));
	const answerOf = (c: Column, property: string): Answer => lookup.get(c.id * 10000 + ids.get(property)!)?.status ?? "none";
	/** Whether a column has the answers that are asked for, apart from one of the rows. */
	const answersWell = (c: Column, apart?: string) => [...chosen.answers].every(([slug, answer]) => slug === apart || answerOf(c, slug) === answer);
	const operationOf = (c: Column) => c.slug.split("/")[2]; // "add", or "add-mul" for a pair
	const structures = [...new Map(columns.map((c) => [c.structure, { slug: c.structure, symbol: c.structure_symbol, name: c.structure_name, group: c.structure_group }])).values()];
	const operations = [...new Map([...columns].sort((a, b) => a.rank < b.rank ? -1 : a.rank > b.rank ? 1 : 0).map((c) => [operationOf(c), { slug: operationOf(c), symbol: c.signs, name: c.names, group: c.operation_group }])).values()];
	// each line of filters depends on what is chosen in the others
	const matching = columns.filter((c) => answersWell(c));
	const onStructures = matching.filter((c) => !chosen.structures.size || chosen.structures.has(c.structure));
	const withOperations = matching.filter((c) => !chosen.operations.size || chosen.operations.has(operationOf(c)));
	const slugs = (among: Column[], slug: (c: Column) => string) => ({
		available: new Set(among.map(slug)),
		known: new Set(among.filter((c) => c.known > 1).map(slug)),
	});
	const filtered = chosen.structures.size + chosen.operations.size > 0;
	const before = columns.filter((c) => (!chosen.structures.size || chosen.structures.has(c.structure)) && (!chosen.operations.size || chosen.operations.has(operationOf(c))) && (filtered || c.known > 1));
	const shown = before.filter((c) => answersWell(c));
	const groups = structures.map((s) => ({ ...s, size: shown.filter((c) => c.structure === s.slug).length })).filter((g) => g.size);
	// all of them stay in place when one of them is used as a filter
	const usedRows = rows.filter((r) => filtered || before.some((c) => lookup.has(c.id * 10000 + r.id)));
	// a row that filters the columns cannot be out of sight
	const named = wording(chosen.text);
	const pinned = usedRows.filter((r) => chosen.pins.has(r.slug));
	const unpinned = usedRows.filter((r) => !chosen.pins.has(r.slug) && (named(r) || chosen.answers.has(r.slug)));
	const hidden = usedRows.length - pinned.length - unpinned.length;
	// "group", "monoid"… close the list: a line sets them apart from the properties they are made of
	const firstNamed = unpinned.findLastIndex((r) => !r.composite) + 1;
	const next = (property: string, back: boolean) => {
		const found = new Set(before.filter((c) => answersWell(c, property)).map((c) => answerOf(c, property)));
		const steps = [undefined, ...ANSWERS.filter((a) => found.has(a))];
		const step = steps.at((steps.indexOf(chosen.answers.get(property)) + (back ? -1 : 1)) % steps.length);
		const answers = new Map(chosen.answers);
		if (step) answers.set(property, step); else answers.delete(property);
		replace(...address({ answers }));
	};
	const pin = (property: string) => {
		const pins = new Set(chosen.pins);
		if (!pins.delete(property)) pins.add(property);
		replace(...address({ pins }));
	};
	const starts = new Set(groups.map((g) => shown.find((c) => c.structure === g.slug)!.id));

	const line = (r: Row, i: number, first = false) => (
		<Line key={r.id} index={i} className={first ? "first-named" : ""} width={shown.length}
			head={<><Pin name={r.name} pinned={chosen.pins.has(r.slug)} go={() => pin(r.slug)} /><RowFilter name={r.name} answer={chosen.answers.get(r.slug)} go={(back) => next(r.slug, back)} /><PropertyLink kind={kind} slug={r.slug} name={r.name} title={spoken(r)} /> <Aliases names={r.aliases} /></>}
			cells={() => shown.slice(0, reach).map((c) => {
				const cell = lookup.get(c.id * 10000 + r.id);
				return <td key={c.id} className={starts.has(c.id) ? "start" : ""}>{cell && <a href={algebraHref(c.slug, r.slug)}><Mark {...cell} /></a>}</td>;
			})} />
	);

	return (
		<>
			<KindTabs page="table" kind={kind} />
			<div className="tools">
				<Chips label="Structures" choices={structures} chosen={chosen.structures} {...slugs(withOperations, (c) => c.structure)} link={(structures) => link({ structures })} />
				<Chips label="Operations" choices={operations} chosen={chosen.operations} {...slugs(onStructures, operationOf)} link={(operations) => link({ operations })} />
				<Legend />
			</div>
			{shown.length === 0 && <p>Nothing goes with all these filters. <a href={href(`table/${kind}`)}>Show all</a></p>}
			<div className="matrix" ref={matrix} onScroll={extend} tabIndex={0} role="region" aria-label="Properties by algebra">
				<style ref={column} />
				<table onPointerOver={(event) => { highlight(event); explain(event, shown, [pinned, unpinned]); }} onPointerLeave={highlight}>
					<thead>
						<tr>
							<th rowSpan={2} className="corner">
								<RowSearch key={kind} text={chosen.text} go={(text) => replace(...address({ text }))} />
								{(chosen.answers.size > 0 || chosen.text) && <a href={link({ answers: new Map(), text: "" })} title="Clear the filters of the rows. The pins stay">Clear</a>}
								{shown.length} {shown.length === 1 ? "column" : "columns"}
								{hidden > 0 && <span className="rows">, {usedRows.length - hidden} of {usedRows.length} rows</span>}
							</th>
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
					{pinned.length > 0 && <tbody className="pinned">{pinned.map((r, i) => line(r, i))}</tbody>}
					<tbody>
						{unpinned.map((r, i) => line(r, i, i === firstNamed && i > 0))}
						{hidden > 0 && unpinned.length + pinned.length === 0 && <tr><th scope="row" className="none">No property is called that</th><td colSpan={shown.length} /></tr>}
					</tbody>
				</table>
			</div>
		</>
	);
}
