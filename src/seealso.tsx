import type { ReactNode } from "react";
import { useQuery } from "./db";
import { KINDS, type Evidence, type Kind, type Status } from "./model";
import { href } from "./router";
import { algebraHref, article, Mark, spoken, Sym } from "./ui";

// The end of a page: what is worth comparing with its subject, from data/see_also.toml.

function Section({ children }: { children: ReactNode }) {
	return <section className="see-also"><h2>See also</h2>{children}</section>;
}

/** The operation ∧ and the relation ∧ are written the same way, so this says which one it is. */
const AsKind = ({ kind, here }: { kind: Kind | null; here?: Kind }) =>
	kind && here && kind !== here ? <span className="hint"> as {article(KINDS[kind].name)}</span> : null;

interface Similar { type: string; kind: Kind | null; slug: string; symbol: string | null; name: string; description: string | null; definition: string | null; variables: string | null }

/** For the page of a structure, an operation or a property. */
export function SeeAlso({ type, id, kind: here }: { type: "structure" | "operation" | "property"; id: number; kind?: Kind }) {
	const symbol = type === "property" ? "NULL" : "x.symbol", kind = type === "structure" ? "NULL" : "x.kind";
	const [definition, variables] = type === "property" ? ["x.definition", "x.variables"] : ["NULL", "NULL"];
	const similar = useQuery<Similar>(
		`SELECT s.type, ${kind} AS kind, x.slug, ${symbol} AS symbol, x.name, x.description, ${definition} AS definition, ${variables} AS variables
		 FROM see_also s JOIN ${type} x ON x.id = s.other_id WHERE s.type = ? AND s.id = ? ORDER BY s.position`, [type, id]);
	if (!similar?.length) return null;
	return (
		<Section>
			<ul className="algebras">
				{similar.map((s) => (
					<li key={`${s.kind}/${s.slug}`}>
						<a href={href(`${type}/${s.kind ? `${s.kind}/` : ""}${s.slug}`)} title={spoken(s) ?? s.description ?? undefined}>
							{s.symbol && s.symbol !== s.name && <Sym>{s.symbol} </Sym>}{s.name}
						</a>
						<AsKind kind={s.kind} here={here} />
					</li>
				))}
			</ul>
		</Section>
	);
}

interface Neighbour { slug: string; kind: Kind; symbol: string; status: Status | null; evidence: Evidence | null; detail: string | null }
interface Sibling { slug: string; name: string; definition: string | null; variables: string | null; status: Status | null; evidence: Evidence | null }

const ALONE = "('endorelation', 'unary', 'binary', 'nary')"; // the kinds with a single operation

/** For the page of an algebra, or of one of its properties: the same operation on similar
 *  structures, similar operations on the same structure, and similar properties. */
export function SeeAlsoAlgebra({ slug, structure, property }: { slug: string; structure: string; property?: string }) {
	const facts = "LEFT JOIN property p ON p.kind = b.kind AND p.slug = ?2 LEFT JOIN assertion x ON x.algebra_id = b.id AND x.property_id = p.id";
	const elsewhere = useQuery<Neighbour>(
		`SELECT b.slug, b.kind, b.symbol, x.status, x.evidence, x.detail
		 FROM algebra a JOIN see_also s ON s.type = 'structure' AND s.id = a.structure_id
		 JOIN structure t ON t.id = s.other_id JOIN algebra b ON b.slug = a.kind || '/' || t.slug || '/' || ?3 ${facts}
		 WHERE a.slug = ?1 ORDER BY s.position`, [slug, property ?? null, slug.split("/")[2]]);
	// one of the operations is replaced, and the others stay. A relation can also be like an operation.
	const others = useQuery<Neighbour>(
		`SELECT b.slug, b.kind, b.symbol, x.status, x.evidence, x.detail
		 FROM algebra a JOIN algebra_operation o ON o.algebra_id = a.id JOIN see_also s ON s.type = 'operation' AND s.id = o.operation_id
		 JOIN algebra b ON b.structure_id = a.structure_id AND (b.kind = a.kind OR ?2 IS NULL AND a.kind IN ${ALONE} AND b.kind IN ${ALONE})
		 JOIN algebra_operation r ON r.algebra_id = b.id AND r.position = o.position AND r.operation_id = s.other_id ${facts}
		 WHERE a.slug = ?1 AND NOT EXISTS (
			SELECT 1 FROM algebra_operation u JOIN algebra_operation v ON v.algebra_id = b.id AND v.position = u.position
			WHERE u.algebra_id = a.id AND u.position <> o.position AND u.operation_id <> v.operation_id)
		 GROUP BY b.id ORDER BY o.position, min(s.position)`, [slug, property ?? null]);
	const properties = useQuery<Sibling>(
		`SELECT q.slug, q.name, q.definition, q.variables, x.status, x.evidence
		 FROM algebra a JOIN property p ON p.kind = a.kind AND p.slug = ?2 JOIN see_also s ON s.type = 'property' AND s.id = p.id
		 JOIN property q ON q.id = s.other_id AND q.kind = p.kind LEFT JOIN assertion x ON x.algebra_id = a.id AND x.property_id = q.id
		 WHERE a.slug = ?1 ORDER BY s.position`, [slug, property ?? null]);
	if (!elsewhere?.length && !others?.length && !properties?.length) return null;
	const mark = ({ status, evidence }: { status: Status | null; evidence: Evidence | null }) =>
		property && <><Mark status={status ?? undefined} evidence={evidence ?? undefined} /> </>;
	const algebras = (title: ReactNode, list?: Neighbour[]) => list && list.length > 0 && (
		<>
			<h3>{title}</h3>
			<ul className="algebras">
				{list.map((n) => <li key={n.slug}><a href={algebraHref(n.slug, property)} title={n.detail ?? undefined}>{mark(n)}<Sym>{n.symbol}</Sym></a><AsKind kind={n.kind} here={slug.split("/")[0] as Kind} /></li>)}
			</ul>
		</>
	);
	return (
		<Section>
			{properties && properties.length > 0 && (
				<>
					<h3>Similar properties</h3>
					<ul className="algebras">
						{properties.map((q) => <li key={q.slug}><a href={algebraHref(slug, q.slug)} title={spoken(q) ?? undefined}>{mark(q)}{q.name}</a></li>)}
					</ul>
				</>
			)}
			{algebras("On similar structures", elsewhere)}
			{algebras(<>Similar operations on <Sym>{structure}</Sym></>, others)}
		</Section>
	);
}
