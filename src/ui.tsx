import { Children, Component, useEffect, useMemo, useState, type ReactNode } from "react";
import { formulate } from "./formulation";
import { parse, plain, type Part } from "./notation";
import { ALIASES, EVIDENCE, KINDS, partOf, STATUS, wikipediaUrl, type Assertion, type Evidence, type Kind, type Language, type Status } from "./model";
import { useQuery } from "./db";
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

const typeset = (parts: Part[]): ReactNode[] => parts.map((part, i) => typeof part === "string" ? part
	: part.shift === "sub" ? <sub key={i}>{typeset(part.parts)}</sub> : <sup key={i}>{typeset(part.parts)}</sup>);

/** Text with its indices and exponents in place. */
export const indices = (text: string | null | undefined) => text && typeset(parse(text));

export function Sym({ children }: { children: ReactNode }) {
	return <span className="math">{Children.map(children, (child) => typeof child === "string" ? indices(child) : child)}</span>;
}

export const article = (noun: string) => `${/^([aeiou]|n-)/i.test(noun) ? "an" : "a"} ${noun}`;

/** A name inside of a sentence: "Real numbers" becomes "real numbers", but "NAND" and "Klein" stay. */
export const lower = (name: string) => /^(?!Klein)\p{Lu}\p{Ll}/u.test(name) ? name[0].toLowerCase() + name.slice(1) : name;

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

/** For ÷, or − on ℕ. What Odbas/Partial.lean says, in words. */
export function PartialOperation({ symbol }: { symbol: string }) {
	return <p><Sym>{symbol}</Sym> is not defined everywhere. Two sides of an equation count as equal when both are defined and are the same, or when neither is defined.</p>;
}

export function EvidenceTag({ evidence }: { evidence: Assertion["evidence"] }) {
	return <span className={`evidence ${evidence}`} title={EVIDENCE[evidence].meaning}>{EVIDENCE[evidence].name}</span>;
}

/** A rule, as it is written in data/rules.toml: "associative & commutative => medial", or
 *  "ring = 1.commutative-group ∧ 2.monoid ∧ distributive". Links to every property but `here`. */
export function Rule({ text, kind, here }: { text: string; kind: Kind; here?: string }) {
	const properties = useProperties();
	return text.split(/((?:[123]+\.)?[a-z0-9]+(?:-[a-z0-9]+)*)/).map((part, i) => {
		if (i % 2 === 0) return part.replace("=>", "⇒").replaceAll("&", "∧").replaceAll("!", "¬");
		// "2.monoid" is about the second operation, "12.ring" about the first two
		const [slug, numbers = ""] = part.split(".").reverse();
		const about = numbers ? partOf(kind, [...numbers].map((n) => Number(n) - 1)) : { kind, signs: "" };
		const property = properties?.find((p) => p.slug === slug && p.kind === about.kind);
		const isHere = `${property?.kind}/${slug}` === here;
		return <span key={i}>{about.signs && `(S,${about.signs}) `}{!property || isHere ? property?.name ?? slug : <PropertyLink {...property} title={spoken(property)} />}</span>;
	});
}

const useProperties = () => useQuery<{ kind: string; slug: string; name: string; aliases: string | null; definition: string | null; variables: string | null }>(
	`SELECT p.kind, p.slug, p.name, ${ALIASES}, p.definition, p.variables FROM property p`);

/** A definition on one line, for a tooltip. */
export const spoken = (p: { definition: string | null; variables: string | null }) =>
	p.definition && plain(p.variables ? `∀ ${p.variables} ∈ S, ${p.definition}` : p.definition);

/** What a property says: of any algebra, or of one if its `structure` and `operations` are given.
 *  Where it is made of other properties, `link` says where their names lead. */
export function Definition({ kind, definition, variables, context, structure = "S", operations, link = (k, slug) => href(`property/${k}/${slug}`) }: {
	kind: Kind; definition: string; variables: string | null; context: string | null; structure?: string; operations?: string[]; link?: (kind: string, slug: string) => string;
}) {
	const properties = useProperties();
	const say = (text: string) => !operations ? indices(text)
		: formulate(text, structure, operations, KINDS[kind].signs).map((part, i) => part.own ? <b key={i}>{indices(part.text)}</b> : <span key={i}>{indices(part.text)}</span>);
	let about = kind; // "(S,⊕) monoid" is about one operation of a pair
	const parts = definition.split(/( ∧ | ∨ |¬|\(S,[^()]*\) )/).map((part, i) => {
		if (i % 2) about = part.startsWith("(") ? partOf(kind, part.slice(3, -2).split(",").map((sign) => KINDS[kind].signs.indexOf(sign))).kind : kind;
		const plain = (name: string) => name.replaceAll("-", " ");
		const named = i % 2 || !/^[A-Za-z -]{3,}$/.test(part) ? undefined
			: properties?.find((p) => p.kind === about && [p.name, ...p.aliases?.split(", ") ?? []].some((name) => plain(name) === plain(part)));
		return <span key={i}>{named ? <a href={link(named.kind, named.slug)} title={spoken(named) ?? undefined}>{part}</a> : say(part)}</span>;
	});
	return (
		<div className="definition math">
			{variables && <p>∀ {indices(variables)} ∈ {say("S")},</p>}
			<p>{parts}</p>
			{context && <p className="context">where {say(context)}</p>}
		</div>
	);
}

type Highlight = typeof import("./highlight").highlight;
let loaded: Highlight | undefined;

/** Source code, in color. It shows at once, and gets its colors when the grammars have arrived. */
export function Colored({ source, language }: { source: string; language: Language | "sql" }) {
	const [highlight, setHighlight] = useState<Highlight | undefined>(() => loaded);
	useEffect(() => {
		let current = true;
		import("./highlight").then((module) => {
			loaded = module.highlight;
			if (current) setHighlight(() => loaded);
		}, () => {}); // plain text will do
		return () => { current = false; };
	}, []);
	const lines = useMemo(() => highlight?.(source, language), [highlight, source, language]);
	return lines?.map((line, i) => (
		<span key={i}>{line.map((token, j) => <span key={j} style={{ color: token.color }}>{token.content}</span>)}{"\n"}</span>
	)) ?? source;
}

export function Code(props: { source: string; language: Language | "sql" }) {
	return <pre><Colored {...props} /></pre>;
}

export function Loading() {
	return <p className="loading" role="status">Loading…</p>;
}

export function Missing({ what }: { what: string }) {
	return (
		<main>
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
			<main>
				<h1>The database could not be read</h1>
				<p>Reload the page. If that does not help, the browser may lack WebAssembly, or the server may not support range requests.</p>
				<pre>{message}</pre>
			</main>
		);
	}
}
