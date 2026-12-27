import { Component, useEffect, useState, type ReactNode } from "react";
import type { Token } from "./highlight";
import { EVIDENCE, STATUS, wikipediaUrl, type Assertion, type Evidence, type Language, type Status } from "./model";
import { href } from "./router";

/** The sign for a fact. Its shape says what is true, its weight how well that is known:
 *  solid for proved or derived, outlined for claimed or inferred. */
export function Mark({ status, evidence }: { status?: Status; evidence?: Evidence }) {
	const sure = evidence === "proved" || evidence === "derived";
	const label = status ? `${STATUS[status]}, ${evidence}` : "not known";
	return (
		<svg className={`mark ${status ?? "none"} ${sure ? "sure" : "unsure"}`} viewBox="0 0 16 16" role="img" aria-label={label}>
			{status === "holds" && <circle cx="8" cy="8" r={sure ? 5.5 : 4.75} />}
			{status === "fails" && <path d="M3.5 3.5 12.5 12.5M12.5 3.5 3.5 12.5" />}
			{status === "partial" && <path d="M2.5 9.5C5 5 7 7 8 8S11 11 13.5 6.5" />}
			{status === "unknown" && <path d="M5.5 6a2.5 2.5 0 1 1 3.4 2.3c-.7.3-.9.7-.9 1.5M8 12.4v.2" />}
			{status === "not-applicable" && <path d="M4 8H12" />}
		</svg>
	);
}

export function Sym({ children }: { children: ReactNode }) {
	return <span className="math">{children}</span>;
}

export const algebraHref = (slug: string, property?: string) => href(`algebra/${slug}${property ? `/${property}` : ""}`);

export function AlgebraLink({ slug, symbol }: { slug: string; symbol: string }) {
	return <a href={algebraHref(slug)}><Sym>{symbol}</Sym></a>;
}

export function PropertyLink({ kind, slug, name, title }: { kind: string; slug: string; name: string; title?: string | null }) {
	return <a href={href(`property/${kind}/${slug}`)} title={title ?? undefined}>{name}</a>;
}

/** Another name that people may know it by, beside the main one. */
export function Aliases({ names }: { names?: string | null }) {
	return names ? <span className="aliases">{names}</span> : null;
}

export function Wikipedia({ title }: { title: string | null }) {
	return title ? <a href={wikipediaUrl(title)}>{title} on Wikipedia</a> : null;
}

export function EvidenceTag({ evidence }: { evidence: Assertion["evidence"] }) {
	return <span className={`evidence ${evidence}`} title={EVIDENCE[evidence].meaning}>{EVIDENCE[evidence].name}</span>;
}

/** Rules are stored as they are written in data/rules.toml. */
export function ruleText(text: string): string {
	return text.replace("=>", "⇒").replaceAll("&", "∧").replaceAll("!", "¬").replaceAll("1.", "⊕ ").replaceAll("2.", "⊗ ");
}

/** Source code. It shows at once, and gets its colors when the grammars have arrived. */
export function Code({ source, language, updated }: { source: string; language: Language; updated?: string | null }) {
	const [lines, setLines] = useState<Token[][]>();
	useEffect(() => {
		let current = true;
		import("./highlight").then(({ highlight }) => highlight(source, language))
			.then((found) => { if (current) setLines(found); }, () => {}); // plain text will do
		return () => { current = false; };
	}, [source, language]);
	return (
		<figure className="code">
			<pre>
				{lines?.map((line, i) => (
					<span key={i}>{line.map((token, j) => <span key={j} style={{ color: token.color }}>{token.content}</span>)}{"\n"}</span>
				)) ?? source}
			</pre>
			{updated && <figcaption>Last updated <time>{updated}</time></figcaption>}
		</figure>
	);
}

export function Loading() {
	return <p className="loading" role="status">Loading…</p>;
}

export function Missing({ what }: { what: string }) {
	return (
		<main className="text">
			<h1>Nothing here</h1>
			<p>The database has no {what}. It may have been renamed; <a href="#/">look for it in the table</a>.</p>
		</main>
	);
}

export class Failure extends Component<{ children: ReactNode }, { error?: unknown }> {
	state: { error?: unknown } = {};
	static getDerivedStateFromError(error: unknown) { return { error }; }
	render() {
		if (!this.state.error) return this.props.children;
		const message = this.state.error instanceof Error ? this.state.error.message : String(this.state.error);
		return (
			<main className="text">
				<h1>The database could not be read</h1>
				<p>Reload the page. If that does not help, the browser may lack WebAssembly, or the server may not support range requests.</p>
				<pre>{message}</pre>
			</main>
		);
	}
}
