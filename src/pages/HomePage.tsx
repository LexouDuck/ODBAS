import type { ReactNode } from "react";
import { useQuery } from "../db";
import { REPOSITORY, STATUS, type Status } from "../model";
import { algebraHref, Mark, Sym } from "../ui";

const EXAMPLES: [string, ReactNode][] = [
	[algebraHref("pair/int/add-mul", "commutative-ring"), <>Why is <Sym>(ℤ, +, ×)</Sym> a commutative ring?</>],
	[algebraHref("endorelation/bool/imp", "total-order"), <>Implication is a total order on the truth values</>],
	["#/find/binary?is=associative,!commutative", <>Operations that are associative but not commutative</>],
	["#/properties/endorelation", <>What makes a relation a partial order, a preorder, a well-order…</>],
];

const MARKS: [Status, ReactNode?][] = [
	["holds"],
	["where-defined"], // <>Division is medial, though there is no <Sym>a ÷ 0</Sym>.</>],
	["nearly"], // <>With multiplication, the rational numbers are a group, except for 0.</>],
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
		<main className="home">
			<h1>The Online DataBase of Algebraic Structures</h1>
			<br/>
			<p className="lead">
				Is subtraction associative? Is <Sym>⊆</Sym> a total order? Do the integers form a group?<br/>
				Here you can look up which operations, on which sets, have which properties, and read the proof.
			</p>
			<br/>
			<p>
				ODBAS is an exhaustive database for properties of algebras.
				You can use it as a companion for learning set theory, group theory and category theory.
				It answers one question many times over: does this <a href="#/structures">structure</a>, with this <a href="#/operations">operation</a>, have this <a href="#/properties">property</a>?
			</p>
			<p className="enter">
				<a href="#/table">Open the table</a>
				<span>All the answers, shown as several tables: each column is an operation on a structure, and each row a property.</span>
			</p>
			<h2>The algebra property results</h2>
			<p>
				Every answer is proved: either a proof has been formally checked
				(in <a href="https://lean-lang.org/install/">Lean</a>, <a href="https://rocq-prover.org/install">Rocq</a>, or <a href="https://agda.readthedocs.io/en/latest/getting-started/installation.html">Agda</a>),
				or the answer naturally follows from other proofs.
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
			<h2>Places to start</h2>
			<p>Here are some example links to see what can be done with this database:</p>
			<ul className="examples">
				{EXAMPLES.map(([link, text]) => <li key={link}><a href={link}>{text}</a></li>)}
			</ul>
			<h2>The database</h2>
			{meta && (
				<p>
					The database currently consists of {count("algebras")} operations on {count("structures")} structures, and {count("properties")} properties.<br/>
					So far, {number(count("assertions"))} of {number(count("questions"))} questions have an answer and proof, which is {share(count("assertions"), count("questions"))}.
				</p>
			)}
			<p>Everything is open:</p>
			<ul>
				<li><a href="#/sql">query the database directly with SQL</a></li>
				<li><a href="odbas.db" download>download the database</a> (SQLite)</li>
				<li><a href={REPOSITORY}>add a proof or correct a mistake on GitHub</a></li>
			</ul>
		</main>
	);
}