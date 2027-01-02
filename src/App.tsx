import { useEffect } from "react";
import { FIRST, REPOSITORY, type Kind } from "./model";
import { AlgebraPage } from "./pages/AlgebraPage";
import { AssertionPage } from "./pages/AssertionPage";
import { FindPage } from "./pages/FindPage";
import { HomePage } from "./pages/HomePage";
import { OperationPage, OperationsPage } from "./pages/OperationPage";
import { PropertiesPage, PropertyPage } from "./pages/PropertyPage";
import { RulePage, RulesPage } from "./pages/RulePage";
import { Search } from "./pages/Search";
import { SqlPage } from "./pages/SqlPage";
import { StructurePage, StructuresPage } from "./pages/StructurePage";
import { TablePage } from "./pages/TablePage";
import { href, useRoute, type Route } from "./router";
import { toggleTheme, useTheme } from "./theme";
import { Failure, Missing } from "./ui";

const TABS = [
	["table", "Table"], ["find", "Find"], ["structures", "Structures"], ["operations", "Operations"],
	["properties", "Properties"], ["rules", "Rules"], ["sql", "SQL"],
];

function Page({ path, search }: Route) {
	const [page = "home", a, b, c, d] = path;
	switch (page) {
		case "home": return <HomePage />;
		case "table": return <TablePage kind={(a ?? FIRST) as Kind} structures={search.get("on")} operations={search.get("op")} answers={search.get("with")} text={search.get("rows")} pins={search.get("pin")} />;
		case "find": return <FindPage kind={(a ?? FIRST) as Kind} search={search} />;
		case "structures": return <StructuresPage />;
		case "structure": return <StructurePage slug={a ?? ""} />;
		case "properties": return <PropertiesPage kind={(a ?? FIRST) as Kind} />;
		case "property": return <PropertyPage kind={a as Kind} slug={b ?? ""} />;
		case "rules": return <RulesPage kind={(a ?? FIRST) as Kind} />;
		case "rule": return <RulePage kind={a as Kind} slug={b ?? ""} />;
		case "operations": return <OperationsPage kind={(a ?? FIRST) as Kind} />;
		case "operation": return <OperationPage kind={a as Kind} slug={b ?? ""} />;
		case "algebra": return d
			? <AssertionPage algebra={`${a}/${b}/${c}`} property={d} />
			: <AlgebraPage slug={`${a}/${b}/${c}`} />;
		case "sql": return <SqlPage initial={search.get("q")} />;
		default: return <Missing what={`page “${page}”`} />;
	}
}

/** Shows what a click leads to: the moon in the light theme, and the sun in the dark one. */
function ThemeButton() {
	const other = useTheme() === "dark" ? "light" : "dark", name = `Switch to the ${other} theme`;
	return (
		<button type="button" className="theme" onClick={toggleTheme} aria-label={name} title={name}>
			<svg viewBox="0 0 20 20" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" aria-hidden="true">
				{other === "dark"
					? <path d="M16.5 11.8A7 7 0 0 1 8.2 3.5a7 7 0 1 0 8.3 8.3Z" />
					: <><circle cx="10" cy="10" r="3.5" /><path d="M10 1.5v2M10 16.5v2M1.5 10h2M16.5 10h2M4 4l1.4 1.4M14.6 14.6l1.4 1.4M4 16l1.4-1.4M14.6 5.4 16 4" /></>}
			</svg>
		</button>
	);
}

export function App() {
	const route = useRoute();
	const address = route.path.join("/");
	useEffect(() => { scrollTo(0, 0); }, [address]);
	// the page of a property is under "Properties", and so on
	const tab = { structure: "structures", operation: "operations", property: "properties", rule: "rules" }[route.path[0]] ?? route.path[0];
	return (
		<>
			<header className="top">
				<a className="brand" href="#/" title="Online database of algebraic structures">ODBAS</a>
				<nav aria-label="Pages">
					{TABS.map(([path, name]) => (
						<a key={path} href={href(path)} aria-current={tab === path ? "page" : undefined}>{name}</a>
					))}
				</nav>
				<Search />
				<ThemeButton />
			</header>
			<Failure key={address}><Page {...route} /></Failure>
			<footer>
				All data comes from <a href={REPOSITORY}>the repository</a>. To add or correct something, open a pull request there.
			</footer>
		</>
	);
}
