import { useId, useRef, useState } from "react";
import { query } from "../db";
import { KINDS, type Kind } from "../model";
import { Aliases, article, Sym } from "../ui";

/** `kind` is null for a structure. */
interface Entry {
	type: "structure" | "operation" | "property" | "algebra";
	kind: Kind | null;
	path: string;
	name: string;
	symbol: string;
	slug: string;
	aliases: string;
}

// Small enough to fetch once, the first time someone uses the box.
const ENTRIES = `
	SELECT 'structure' AS type, NULL AS kind, 'structure/' || slug AS path, name, symbol, slug,
		ifnull((SELECT group_concat(value, ', ') FROM alias WHERE structure_id = s.id AND type <> 'parameter'), '') AS aliases FROM structure s
	UNION ALL SELECT 'operation', kind, 'operation/' || kind || '/' || slug, name, symbol, slug,
		ifnull((SELECT group_concat(value, ', ') FROM alias WHERE operation_id = o.id), '') FROM operation o
	UNION ALL SELECT 'property', kind, 'property/' || kind || '/' || slug, name, '', slug,
		ifnull((SELECT group_concat(value, ', ') FROM alias WHERE property_id = p.id), '') FROM property p
	UNION ALL SELECT 'algebra', a.kind, 'algebra/' || a.slug,
		(SELECT group_concat(o.name, ' and ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) || ' on ' || lower(s.name),
		a.symbol, a.slug, '' FROM algebra a JOIN structure s ON s.id = a.structure_id`;

/** What it is, in words. */
function typeOf({ type, kind }: Entry): string {
	if (!kind) return "algebraic structure";
	const { name, plural } = KINDS[kind];
	return type === "operation" ? name : type === "property" ? `property of ${plural.toLowerCase()}` : `structure with ${article(name)}`;
}

const lower = (text: string) => text.toLowerCase();
const squeezed = (text: string) => lower(text).replace(/[\s(),]/g, "");
/** People write antisymmetric, anti-symmetric and anti symmetric. */
const plain = (text: string) => lower(text).replaceAll("-", "");

function rank(entry: Entry, text: string): number {
	const names = [entry.name, ...entry.aliases.split(", ").filter(Boolean)].map(plain);
	const wanted = plain(text);
	if (names.includes(wanted) || (entry.symbol && squeezed(entry.symbol) === squeezed(text))) return 0;
	if (names.some((name) => name.startsWith(wanted))) return 1;
	if (entry.symbol && squeezed(entry.symbol).includes(squeezed(text))) return 2;
	const words = `${names.join(" ")} ${plain(entry.slug)}`;
	return wanted.split(/\s+/).every((word) => words.includes(word)) ? 3 : 9;
}

export function Search() {
	const [entries, setEntries] = useState<Entry[]>();
	const [text, setText] = useState("");
	const [active, setActive] = useState(0);
	const list = useId(), box = useRef<HTMLInputElement>(null);
	const wanted = text.trim().toLowerCase();
	const results = wanted && entries
		? entries.map((entry) => ({ entry, rank: rank(entry, wanted) })).filter((r) => r.rank < 9)
			.sort((x, y) => x.rank - y.rank).slice(0, 9).map((r) => r.entry)
		: [];
	const go = (entry: Entry) => { location.hash = `#/${entry.path}`; setText(""); };
	return (
		<form className="search" role="search" onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setText(""); }}
			onSubmit={(e) => {
				e.preventDefault();
				if (results[active]) go(results[active]);
				else box.current!.focus();
			}}>
			<input ref={box} type="search" enterKeyHint="search" placeholder="Search" aria-label="Search structures, operations and properties" value={text}
				role="combobox" aria-expanded={!!wanted} aria-controls={list} aria-activedescendant={results[active] ? `${list}-${active}` : undefined}
				onFocus={() => { if (!entries) query<Entry>(ENTRIES).then(setEntries, () => setEntries([])); }}
				onChange={(e) => { setText(e.target.value); setActive(0); }}
				onKeyDown={(e) => {
					if (e.key === "ArrowDown") { e.preventDefault(); setActive(Math.min(active + 1, results.length - 1)); }
					if (e.key === "ArrowUp") { e.preventDefault(); setActive(Math.max(active - 1, 0)); }
					if (e.key === "Escape") setText("");
				}} />
			<button type="submit" aria-label="Search" title="Search">
				<svg viewBox="0 0 20 20" fill="none" stroke="currentColor" strokeWidth="1.75" strokeLinecap="round" aria-hidden="true"><circle cx="8.5" cy="8.5" r="5.5" /><path d="M12.75 12.75 17.5 17.5" /></svg>
			</button>
			{wanted && (
				<ul id={list} role="listbox">
					{results.map((entry, i) => (
						<li key={entry.path} id={`${list}-${i}`} role="option" aria-selected={i === active} tabIndex={-1} onClick={() => go(entry)}>
							{entry.symbol && <Sym>{entry.symbol}</Sym>} {entry.name} <Aliases names={entry.aliases} /> <span className="type">{typeOf(entry)}</span>
						</li>
					))}
					{results.length === 0 && <li className="none">{entries ? "No match" : "Loading…"}</li>}
				</ul>
			)}
		</form>
	);
}
