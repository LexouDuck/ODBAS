import type { ReactNode } from "react";
import { useQuery } from "../db";
import { FIRST, REPOSITORY, STATUS, type Status } from "../model";
import { algebraHref, Mark, Sym } from "../ui";
import { Table } from "./TablePage";

const EXAMPLES: [string, ReactNode][] = [
	[algebraHref("pair/int/add-mul", "commutative-ring"), <>Why is <Sym>(ℤ, +, ×)</Sym> a commutative ring?</>],
	[algebraHref("endorelation/bool/imp", "total-order"), <>Implication is a total order on the truth values</>],
	["#/find/binary?is=associative,!commutative", <>Operations that are associative but not commutative</>],
	["#/properties/endorelation", <>What makes a relation a partial order, a preorder, a well-order…</>],
];

const MARKS: [Status, ReactNode?][] = [
	["holds"],
	["where-defined", <>Division is medial, though there is no <Sym>a ÷ 0</Sym>.</>],
	["nearly", <>With multiplication, the rational numbers are a group, except for 0.</>],
	["fails"],
	["not-applicable"],
	["open"],
];

/** Percentages read better than counts, but must not round up to "all". */
const share = (part: number, whole: number) => `${Math.floor((100 * part) / whole)}%`;

export function HomePage() {
	const meta = useQuery<{ key: string; value: string }>("SELECT key, value FROM meta");
	const count = (key: string) => Number(meta?.find((m) => m.key === key)?.value ?? 0);
	const number = (n: number) => n.toLocaleString("en");
	return (
		<main className="full home">
			<div className="text">
				<h1>An online database of algebraic structures</h1>
				<p className="lead">
					Is subtraction associative? Is <Sym>⊆</Sym> a total order? Do the integers form a group?
					Here you can look up which operations, on which sets, have which properties, and read the proof.
				</p>
				<p>
					ODBAS is an exhaustive database for properties of algebras.
					You can use it as a companion for learning set theory, group theory and category theory.
					It answers one question many times over: does this <a href="#/structures">structure</a>, with this operation, have this <a href="#/properties">property</a>?
				</p>
				<h2>What the marks mean</h2>
				<p>
					Every answer is proved: Lean, Rocq or Agda has checked a proof, which you can read, or the answer follows from such proofs.
					Once <Sym>(ℤ, +)</Sym> is associative, unital and inversible, it is a group.
				</p>
				<dl className="certainty">
					{MARKS.map(([status, example]) => (
						<div key={status}>
							<dt><Mark status={status} /> {STATUS[status].title}</dt>
							<dd>{STATUS[status].meaning} {example}</dd>
						</div>
					))}
					<div>
						<dt>Empty</dt>
						<dd>This database has no proof yet, whether or not the answer is easy.</dd>
					</div>
				</dl>
				{meta && (
					<p>
						So far, {number(count("assertions"))} of {number(count("questions"))} questions have a proved answer, which is {share(count("assertions"), count("questions"))}.
						They are about {count("algebras")} operations on {count("structures")} structures, and {count("properties")} properties.
					</p>
				)}
				<h2>Places to start</h2>
				<ul className="examples">
					{EXAMPLES.map(([link, text]) => <li key={link}><a href={link}>{text}</a></li>)}
				</ul>
				<p>
					Everything is open:{" "}
					<a href={REPOSITORY}>add a proof or correct a mistake on GitHub</a>,{" "}
					<a href="odbas.db" download>download the database</a> (SQLite), or{" "}
					<a href="#/sql">query it here in SQL</a>.
				</p>
				<h2>The table</h2>
				<p>Each column is an operation on a structure, and each row a property. Click on a mark to see the proof.</p>
			</div>
			<Table kind={FIRST} />
		</main>
	);
}
