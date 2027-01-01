import { useQuery, type Value } from "../db";
import { ALIASES, KINDS, type Algebra, type Kind, type Property, type Status } from "../model";
import { replace } from "../router";
import { useSorted, type Column } from "../sort";
import { AlgebraLink, Loading, Missing, PropertyLink, spoken } from "../ui";
import { KindTabs } from "./TablePage";

interface Condition {
	slug: string;
	answer: Answer;
}
type Answer = keyof typeof ANSWERS;
/** What can be asked, with the sign for it in the address: "associative,!commutative". */
const ANSWERS = {
	is:      { name: "is",                  sign: "",  statuses: ["holds"] },
	defined: { name: "is, where defined",   sign: "~", statuses: ["holds", "where-defined"] },
	nearly:  { name: "is, or nearly",       sign: "+", statuses: ["holds", "where-defined", "nearly"] },
	not:     { name: "is not",              sign: "!", statuses: ["fails", "nearly"] },
} satisfies Record<string, { name: string; sign: string; statuses: Status[] }>;
const answers = Object.keys(ANSWERS) as Answer[];

function parse(text: string | null): Condition[] {
	return (text ?? "").split(",").filter(Boolean).map((x) => {
		const answer = answers.find((a) => ANSWERS[a].sign && x.startsWith(ANSWERS[a].sign)) ?? "is";
		return { slug: x.slice(ANSWERS[answer].sign.length), answer };
	});
}

/** An algebra matches when it is known to satisfy every condition. */
function matching(kind: Kind, conditions: Condition[]): [string, Value[]] {
	const parameters: Value[] = [kind];
	const tests = conditions.map(({ slug, answer }) => {
		parameters.push(slug, kind);
		return ` AND EXISTS (SELECT 1 FROM assertion x JOIN property p ON p.id = x.property_id
			WHERE x.algebra_id = a.id AND p.slug = ? AND p.kind = ? AND x.status IN (${ANSWERS[answer].statuses.map((s) => `'${s}'`).join()}))`;
	});
	return [`SELECT a.id, a.slug, a.symbol, a.kind, s.name AS structure,
		(SELECT group_concat(o.name, ' and ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) AS operations
		FROM algebra a JOIN structure s ON s.id = a.structure_id WHERE a.kind = ?${tests.join("")} ORDER BY a.id`, parameters];
}

type Found = Algebra & { structure: string; operations: string };

const COLUMNS: Record<string, Column<Found>> = {
	algebra:   { title: "Algebra",   value: (a) => a.symbol },
	structure: { title: "Structure", value: (a) => a.structure },
	operation: { title: "Operation", value: (a) => a.operations },
};

export function FindPage({ kind, search }: { kind: Kind; search: URLSearchParams }) {
	const conditions = parse(search.get("is"));
	const properties = useQuery<Property & { definition: string | null; variables: string | null }>(`SELECT p.id, p.slug, p.name, p.kind, ${ALIASES}, p.definition, p.variables FROM property p WHERE p.kind = ? ORDER BY p.name`, [kind]);
	const [sql, parameters] = matching(kind, conditions);
	const found = useQuery<Found>(sql, parameters);
	const { sorted, head } = useSorted(found, COLUMNS);
	if (!(kind in KINDS)) return <Missing what={`kind “${kind}”`} />;

	const update = (next: Condition[]) => replace(`find/${kind}`, { is: next.map((c) => ANSWERS[c.answer].sign + c.slug).join(), sort: search.get("sort") ?? "" });
	const about = new Map(properties?.map((p) => [p.slug, p]));
	const name = (slug: string) => about.get(slug)?.name ?? slug;
	return (
		<main>
			<KindTabs page="find" kind={kind} />
			<div className="text">
				<h1>Find a {KINDS[kind].name} by its properties</h1>
				<ul className="conditions">
					{conditions.map((c, i) => (
						<li key={c.slug}>
							<select aria-label={`${name(c.slug)}: is or is not`} value={c.answer}
								onChange={(e) => update(conditions.with(i, { ...c, answer: e.target.value as Answer }))}>
								{answers.map((a) => <option key={a} value={a}>{ANSWERS[a].name}</option>)}
							</select>
							<PropertyLink kind={kind} slug={c.slug} name={name(c.slug)} title={about.has(c.slug) ? spoken(about.get(c.slug)!) : undefined} />
							<button type="button" onClick={() => update(conditions.toSpliced(i, 1))} aria-label={`Remove ${name(c.slug)}`}>Remove</button>
						</li>
					))}
					<li>
						<select aria-label="Add a property" value="" onChange={(e) => update([...conditions, { slug: e.target.value, answer: "is" }])}>
							<option value="">Add a property…</option>
							{properties?.filter((p) => !conditions.some((c) => c.slug === p.slug)).map((p) => <option key={p.id} value={p.slug}>{p.name}{p.aliases && ` (${p.aliases})`}</option>)}
						</select>
					</li>
				</ul>
				{conditions.length === 0
					? <p className="hint">Add a property to start. For example, <a href="#/find/binary?is=associative,!commutative">associative but not commutative</a>.</p>
					: !sorted ? <Loading /> : (
						<>
							<p>{sorted.length === 0 ? "None is known to match. Some may match without anyone having proved it." : `${sorted.length} known to match`}</p>
							{sorted.length > 0 && (
								<table className="list results">
									<thead><tr>{Object.keys(COLUMNS).map(head)}</tr></thead>
									<tbody>
										{sorted.map((a) => (
											<tr key={a.id}>
												<td><AlgebraLink {...a} /></td>
												<td>{a.structure}</td>
												<td>{a.operations}</td>
											</tr>
										))}
									</tbody>
								</table>
							)}
						</>
					)}
			</div>
		</main>
	);
}
