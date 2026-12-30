import { useQuery, type Value } from "../db";
import { ALIASES, KINDS, type Algebra, type Evidence, type Kind, type Property } from "../model";
import { replace } from "../router";
import { AlgebraLink, Loading, Missing } from "../ui";
import { KindTabs } from "./TablePage";

interface Condition { slug: string; holds: boolean }

function parse(text: string | null): Condition[] {
	return (text ?? "").split(",").filter(Boolean).map((x) => ({ slug: x.replace("!", ""), holds: !x.startsWith("!") }));
}

/** An algebra matches when it is known to satisfy every condition. */
function matching(kind: Kind, conditions: Condition[], sure: boolean): [string, Value[]] {
	const parameters: Value[] = [kind];
	const tests = conditions.map(({ slug, holds }) => {
		parameters.push(slug, kind);
		return ` AND EXISTS (SELECT 1 FROM assertion x JOIN property p ON p.id = x.property_id
			WHERE x.algebra_id = a.id AND p.slug = ? AND p.kind = ? AND x.status IN (${holds ? "'holds'" : "'fails', 'partial'"})
			${sure ? "AND x.evidence IN ('proved', 'derived')" : ""})`;
	});
	const doubt = `(SELECT count(*) FROM assertion x JOIN property p ON p.id = x.property_id WHERE x.algebra_id = a.id
		AND p.slug IN (${conditions.map(() => "?").join()}) AND x.evidence IN ('claimed', 'inferred'))`;
	return [`SELECT a.id, a.slug, a.symbol, a.kind, s.name AS structure,
		(SELECT group_concat(o.name, ' and ') FROM algebra_operation ao JOIN operation o ON o.id = ao.operation_id WHERE ao.algebra_id = a.id) AS operations,
		CASE WHEN ${doubt} THEN 'claimed' ELSE 'proved' END AS evidence
		FROM algebra a JOIN structure s ON s.id = a.structure_id WHERE a.kind = ?${tests.join("")} ORDER BY a.id`, [...conditions.map((c) => c.slug), ...parameters]];
}

export function FindPage({ kind, search }: { kind: Kind; search: URLSearchParams }) {
	const conditions = parse(search.get("is"));
	const sure = search.get("proved") === "1";
	const properties = useQuery<Property>(`SELECT p.id, p.slug, p.name, p.kind, ${ALIASES} FROM property p WHERE p.kind = ? ORDER BY p.name`, [kind]);
	const [sql, parameters] = matching(kind, conditions, sure);
	const found = useQuery<Algebra & { structure: string; operations: string; evidence: Evidence }>(sql, parameters);
	if (!(kind in KINDS)) return <Missing what={`kind “${kind}”`} />;

	const update = (next: Condition[], onlySure = sure) => replace(`find/${kind}`, {
		is: next.map((c) => (c.holds ? "" : "!") + c.slug).join(), proved: onlySure ? "1" : "",
	});
	const names = new Map(properties?.map((p) => [p.slug, p.name]));
	return (
		<main>
			<KindTabs page="find" kind={kind} />
			<div className="text">
				<h1>Find a {KINDS[kind].name} by its properties</h1>
				<ul className="conditions">
					{conditions.map((c, i) => (
						<li key={c.slug}>
							<select aria-label={`${names.get(c.slug)}: is or is not`} value={c.holds ? "is" : "not"}
								onChange={(e) => update(conditions.with(i, { ...c, holds: e.target.value === "is" }))}>
								<option value="is">is</option>
								<option value="not">is not</option>
							</select>
							<span>{names.get(c.slug) ?? c.slug}</span>
							<button type="button" onClick={() => update(conditions.toSpliced(i, 1))} aria-label={`Remove ${names.get(c.slug)}`}>Remove</button>
						</li>
					))}
					<li>
						<select aria-label="Add a property" value="" onChange={(e) => update([...conditions, { slug: e.target.value, holds: true }])}>
							<option value="">Add a property…</option>
							{properties?.filter((p) => !conditions.some((c) => c.slug === p.slug)).map((p) => <option key={p.id} value={p.slug}>{p.name}{p.aliases && ` (${p.aliases})`}</option>)}
						</select>
					</li>
				</ul>
				<label className="check">
					<input type="checkbox" checked={sure} onChange={(e) => update(conditions, e.target.checked)} /> Use checked proofs only
				</label>
				{conditions.length === 0
					? <p className="hint">Add a property to start. For example, <a href="#/find/binary?is=associative,!commutative">associative but not commutative</a>.</p>
					: !found ? <Loading /> : (
						<>
							<p>{found.length === 0 ? "None is known to match. Some may match without anyone having recorded it." : `${found.length} known to match`}</p>
							{found.length > 0 && (
								<table className="list results">
									<thead><tr><th scope="col" /><th scope="col">Structure</th><th scope="col">Operation</th></tr></thead>
									<tbody>
										{found.map((a) => (
											<tr key={a.id} className={a.evidence}>
												<td><AlgebraLink {...a} /></td>
												<td>{a.structure}</td>
												<td>{a.operations}</td>
											</tr>
										))}
									</tbody>
								</table>
							)}
							{found.some((a) => a.evidence === "claimed") && <p className="hint">Faded: relies on a claim without a checked proof.</p>}
						</>
					)}
			</div>
		</main>
	);
}
