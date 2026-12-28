import { useEffect } from "react";
import { REPOSITORY, type Kind } from "./model";
import { AlgebraPage } from "./pages/AlgebraPage";
import { AssertionPage } from "./pages/AssertionPage";
import { CorrectionsPage } from "./pages/CorrectionsPage";
import { FindPage } from "./pages/FindPage";
import { HomePage } from "./pages/HomePage";
import { OperationPage, OperationsPage } from "./pages/OperationPage";
import { PropertiesPage, PropertyPage } from "./pages/PropertyPage";
import { Search } from "./pages/Search";
import { SqlPage } from "./pages/SqlPage";
import { StructurePage, StructuresPage } from "./pages/StructurePage";
import { TablePage } from "./pages/TablePage";
import { href, useRoute, type Route } from "./router";
import { Failure, Missing } from "./ui";

const TABS = [
	["table", "Table"], ["find", "Find"], ["structures", "Structures"], ["operations", "Operations"],
	["properties", "Properties"], ["corrections", "To correct"], ["sql", "SQL"],
];

function Page({ path, search }: Route) {
	const [page = "home", a, b, c, d] = path;
	switch (page) {
		case "home": return <HomePage />;
		case "table": return <TablePage kind={(a ?? "binary") as Kind} only={search.get("on")} />;
		case "find": return <FindPage kind={(a ?? "binary") as Kind} search={search} />;
		case "structures": return <StructuresPage />;
		case "structure": return <StructurePage slug={a ?? ""} />;
		case "properties": return <PropertiesPage kind={(a ?? "binary") as Kind} />;
		case "property": return <PropertyPage kind={a as Kind} slug={b ?? ""} />;
		case "operations": return <OperationsPage kind={(a ?? "binary") as Kind} />;
		case "operation": return <OperationPage kind={a as Kind} slug={b ?? ""} />;
		case "algebra": return d
			? <AssertionPage algebra={`${a}/${b}/${c}`} property={d} />
			: <AlgebraPage slug={`${a}/${b}/${c}`} />;
		case "corrections": return <CorrectionsPage />;
		case "sql": return <SqlPage initial={search.get("q")} />;
		default: return <Missing what={`page “${page}”`} />;
	}
}

export function App() {
	const route = useRoute();
	const address = route.path.join("/");
	useEffect(() => { scrollTo(0, 0); }, [address]);
	// the page of a property is under "Properties", and so on
	const tab = { structure: "structures", operation: "operations", property: "properties" }[route.path[0]] ?? route.path[0];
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
			</header>
			<Failure key={address}><Page {...route} /></Failure>
			<footer>
				Every fact comes from <a href={REPOSITORY}>the repository</a>. To add or correct one, open a pull request there.
			</footer>
		</>
	);
}
