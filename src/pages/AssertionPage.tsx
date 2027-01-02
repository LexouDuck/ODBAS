import { useState } from "react";
import { useQuery } from "../db";
import { ALIASES, EVIDENCE, LANGUAGE, sourceUrl, STATUS, type Assertion, type Kind, type Language, type Status } from "../model";
import { href } from "../router";
import { SeeAlsoAlgebra } from "../seealso";
import { algebraHref, AlgebraLink, Code, Definition, Loading, Mark, Missing, PartialOperation, PropertyLink, Rule, Sym } from "../ui";

interface Head extends Partial<Assertion> {
	algebra_id: number;
	property_id: number;
	symbol: string;
	kind: Kind;
	name: string;
	aliases: string | null;
	definition: string | null;
	variables: string | null;
	context: string | null;
	note: string | null;
	structure: string;
	parameters: string | null;
	partial: number;
}
interface Proof {
	id: number;
	language: Language;
	state: "checked" | "incomplete" | "written";
	verdict: Status;
	path: string;
	line: number | null;
	end_line: number | null;
	axioms: string | null;
	updated: string | null;
}
interface Premise {
	algebra: string;
	symbol: string;
	slug: string;
	name: string;
	status: Status;
	detail: string | null;
}

const STATE = {
	checked: "Checked",
	incomplete: "Incomplete: it relies on an unproved step",
	written: "Not machine-checked",
};

function Source({ id, language }: Proof) {
	const rows = useQuery<{ source: string }>("SELECT source FROM proof_source WHERE proof_id = ?", [id], "all");
	return rows ? <Code source={rows[0]?.source ?? ""} language={language} /> : <Loading />;
}

interface Theorem {
	name: string;
	source: string;
	library: string | null;
	path: string;
	line: number;
	end_line: number;
}

/** A proof may be no more than the name of a theorem: this is what that theorem says. */
function Theorems({ id, language }: Proof) {
	const rows = useQuery<Theorem>(`
		SELECT t.name, t.source, t.library, t.path, t.line, t.end_line FROM proof_theorem p JOIN theorem t ON t.id = p.theorem_id
		WHERE p.proof_id = ? ORDER BY p.position`, [id], "all");
	if (!rows?.length) return null;
	return (
		<div className="referred">
			<h3>What it refers to</h3>
			{rows.map((t) => (
				<div key={t.path + t.name} className="written">
					<Code source={t.source} language={language} />
					<p className="links">
						<a href={t.library ? `${t.path}#L${t.line}-L${t.end_line}` : sourceUrl(t.path, t.line, t.end_line)}>{t.name}</a>
						{t.library && <span>from {t.library}</span>}
					</p>
				</div>
			))}
		</div>
	);
}

function ProofItem({ proof, open: initially }: { proof: Proof; open: boolean }) {
	const [open, setOpen] = useState(initially);
	return (
		<details className={`proof ${proof.state}`} open={open} onToggle={(e) => setOpen(e.currentTarget.open)}>
			<summary>
				<Mark status={proof.verdict} />
				<strong>{LANGUAGE[proof.language]}</strong> <span>{STATE[proof.state]}{proof.verdict === "nearly" || proof.verdict === "where-defined" ? `: it ${STATUS[proof.verdict].name}` : ""}</span>
			</summary>
			{open && <Source {...proof} />}
			<p className="links">
				<a href={sourceUrl(proof.path, proof.line, proof.end_line)}>{proof.path}</a>
				{proof.axioms && <span>Axioms: {proof.axioms.replaceAll(" ", ", ")}</span>}
				{proof.updated && <span className="updated">Last updated <time>{proof.updated}</time></span>}
			</p>
			{open && <Theorems {...proof} />}
		</details>
	);
}

export function AssertionPage({ algebra, property }: { algebra: string; property: string }) {
	const kind = algebra.split("/")[0] as Kind;
	const heads = useQuery<Head>(`
		SELECT a.id AS algebra_id, p.id AS property_id, a.symbol, a.kind, p.name, ${ALIASES}, p.definition, p.variables, p.context, p.note, s.symbol AS structure, a.parameters,
			x.status, x.evidence, x.detail,
			EXISTS (SELECT 1 FROM assertion y JOIN property c ON c.id = y.property_id AND c.kind = a.kind AND c.kind IN ('unary', 'binary') AND c.slug = 'closed' WHERE y.algebra_id = a.id AND y.status IN ('fails', 'nearly')) AS partial
		FROM algebra a JOIN structure s ON s.id = a.structure_id JOIN property p ON p.kind = ? AND p.slug = ? LEFT JOIN assertion x ON x.algebra_id = a.id AND x.property_id = p.id
		WHERE a.slug = ?`, [kind, property, algebra]);
	const operations = useQuery<{ symbol: string }>(`
		SELECT o.symbol FROM algebra a JOIN algebra_operation ao ON ao.algebra_id = a.id JOIN operation o ON o.id = ao.operation_id
		WHERE a.slug = ? ORDER BY ao.position`, [algebra]);
	if (!heads || !operations) return <main><Loading /></main>;
	if (!heads[0]) return <Missing what={`property “${property}” for “${algebra}”`} />;
	return <Answer key={`${algebra}/${property}`} head={heads[0]} operations={operations.map((o) => o.symbol)} algebra={algebra} property={property} />;
}

function Answer({ head, operations, algebra, property }: { head: Head; operations: string[]; algebra: string; property: string }) {
	const key = [head.algebra_id, head.property_id];
	const proofs = useQuery<Proof>(`
		SELECT id, language, state, verdict, path, line, end_line, axioms, updated FROM proof WHERE algebra_id = ? AND property_id = ?
		ORDER BY CASE state WHEN 'checked' THEN 1 WHEN 'incomplete' THEN 2 ELSE 3 END, verdict IN ('nearly', 'where-defined') DESC, language = 'lean' DESC, id`, key, "all");
	const rules = useQuery<{ kind: Kind; slug: string; text: string; origin: string }>(`
		SELECT r.kind, r.slug, r.text, r.origin FROM derivation d JOIN rule r ON r.id = d.rule_id WHERE d.algebra_id = ? AND d.property_id = ?`, key, "all");
	const premises = useQuery<Premise>(`
		SELECT a.slug AS algebra, a.symbol, p.slug, p.name, x.status, x.detail FROM derivation_premise d
		JOIN algebra a ON a.id = d.premise_algebra_id JOIN property p ON p.id = d.premise_property_id
		JOIN assertion x ON x.algebra_id = a.id AND x.property_id = p.id WHERE d.algebra_id = ? AND d.property_id = ?`, key, "all");
	return (
		<main>
			<div className="title">
				<h1><AlgebraLink slug={algebra} symbol={head.symbol} /> <PropertyLink kind={head.kind} slug={property} name={head.name} /></h1>
				{head.aliases && <p><span className="hint">Other names: </span>{head.aliases}</p>}
				<p className="answer">
					<Mark status={head.status} />
					{head.status ? <strong>{STATUS[head.status].name}</strong> : <strong>Not proved yet</strong>}
					{head.detail && <Sym>{head.detail}</Sym>}
				</p>
				{head.parameters && (head.status === "holds" || head.status === "fails") && (
					<p>{head.status === "holds" ? "For every" : "Not for every"} <Sym>{head.parameters}</Sym>.</p>
				)}
				{head.status === "not-applicable" && <p>It is about something that <Sym>{head.structure}</Sym> does not have.</p>}
				{(head.status === "where-defined" || head.status === "nearly" || head.status === "open") && <p>{STATUS[head.status].meaning}</p>}
				{head.evidence && <p className="hint">{EVIDENCE[head.evidence].meaning}</p>}
			</div>
			{head.definition && (
				<Definition {...head} definition={head.definition} operations={operations}
					link={(k, slug) => k === head.kind ? algebraHref(algebra, slug) : href(`property/${k}/${slug}`)} />
			)}
			{head.partial > 0 && property !== "closed" && <PartialOperation symbol={operations[0]} />}
			{rules?.map((r) => (
				<section key={r.text}>
					<h2>Why</h2>
					<p>
						{r.origin === "definition" ? <>By <a href={href(`rule/${r.kind}/${r.slug}`)}>definition</a>, </> : <>By <a href={href(`rule/${r.kind}/${r.slug}`)}>the rule</a> </>}<Rule {...r} />
						{premises && premises.length > 0 && ", since:"}
					</p>
					<ul className="facts">
						{premises?.map((p) => (
							<li key={p.algebra + p.slug}>
								<a href={algebraHref(p.algebra, p.slug)}><Mark {...p} /> <span>{p.algebra !== algebra && <Sym>{p.symbol} </Sym>}{p.name} {STATUS[p.status].name}{p.detail && <>, <Sym>{p.detail}</Sym></>}</span></a>
							</li>
						))}
					</ul>
				</section>
			))}
			{head.status !== "not-applicable" && (
				<section>
					<h2>Proofs</h2>
					{!proofs ? <Loading /> : proofs.length === 0
						? <p>{rules?.length ? "None written directly; none needed." : "None yet."}</p>
						: proofs.map((p, i) => <ProofItem key={p.id} proof={p} open={i === 0} />)}
				</section>
			)}
			<SeeAlsoAlgebra slug={algebra} structure={head.structure} property={property} />
		</main>
	);
}
