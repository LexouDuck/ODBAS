import type { ReactNode } from "react";
import { useQuery } from "../db";
import { REPOSITORY } from "../model";
import { algebraHref, Mark, Sym } from "../ui";
import { Table } from "./TablePage";

const EXAMPLES: [string, ReactNode][] = [
	[algebraHref("pair/int/add-mul", "commutative-ring"), <>Why is <Sym>(ℤ, +, ×)</Sym> a commutative ring?</>],
	[algebraHref("endorelation/bool/imp", "total-order"), <>Implication is a total order on the truth values</>],
	["#/find/binary?is=associative,!commutative", <>Operations that are associative but not commutative</>],
	["#/properties/endorelation", <>What makes a relation a partial order, a preorder, a well-order…</>],
];

/** Percentages read better than counts, but must not round up to "all". */
const share = (part: number, whole: number) => `${Math.floor((100 * part) / whole)}%`;

export function HomePage() {
	const meta = useQuery<{ key: string; value: string }>("SELECT key, value FROM meta");
	const count = (key: string) => Number(meta?.find((m) => m.key === key)?.value ?? 0);
	const sure = count("proved") + count("derived");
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
					ODBAS is a companion for learning set theory, group theory and category theory, and a
					cheat sheet to come back to. It answers one question many times over: does
					this <a href="#/structures">structure</a>, with this operation, have this <a href="#/properties">property</a>?
					What fails is recorded as carefully as what holds.
				</p>
				<h2>How sure is an answer?</h2>
				<dl className="certainty">
					<div>
						<dt><Mark status="holds" evidence="proved" /> <Mark status="fails" evidence="proved" /> Proved</dt>
						<dd>
							Lean, Rocq or Agda has checked a proof, which you can read, or the answer follows from such proofs:
							once <Sym>(ℤ, +)</Sym> is associative, unital and inversible, it is a group.
						</dd>
					</div>
					<div>
						<dt><Mark status="holds" evidence="claimed" /> <Mark status="fails" evidence="claimed" /> Claimed</dt>
						<dd>Someone wrote it down, or it follows from what someone wrote down. It still needs a proof, and may be wrong.</dd>
					</div>
					<div>
						<dt>Blank</dt>
						<dd>Nobody has recorded an answer yet.</dd>
					</div>
				</dl>
				{meta && (
					<p>
						So far, {number(count("assertions"))} of {number(count("questions"))} questions have an
						answer, and {share(sure, count("assertions"))} of these answers are proved.
						They are about {count("algebras")} operations on {count("structures")} structures, and {count("properties")} properties.
					</p>
				)}
				<h2>Places to start</h2>
				<ul className="examples">
					{EXAMPLES.map(([link, text]) => <li key={link}><a href={link}>{text}</a></li>)}
				</ul>
				<p>
					Everything is open: <a href={REPOSITORY}>add a proof or correct a mistake on GitHub</a>, <a href="odbas.db" download>download
					the database</a> (SQLite), or <a href="#/sql">query it here in SQL</a>.
				</p>
				<h2>The table</h2>
				<p>Each column is an operation on a structure, and each row a property. Click on a mark to see the proof.</p>
			</div>
			<Table kind="binary" only={null} />
		</main>
	);
}
