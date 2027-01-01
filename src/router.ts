import { useSyncExternalStore } from "react";

// Routes live in the hash, because GitHub Pages cannot rewrite unknown paths to index.html.

export interface Route {
	path: string[];
	search: URLSearchParams;
}

function subscribe(listener: () => void) {
	addEventListener("hashchange", listener);
	return () => removeEventListener("hashchange", listener);
}

export function useRoute(): Route {
	const hash = useSyncExternalStore(subscribe, () => location.hash);
	const [path, search] = hash.replace(/^#\/?/, "").split("?");
	return { path: path.split("/").filter(Boolean).map(decodeURIComponent), search: new URLSearchParams(search) };
}

export function href(path: string, search?: Record<string, string>): string {
	const query = new URLSearchParams(Object.entries(search ?? {}).filter(([, value]) => value)).toString();
	return `#/${path}${query ? `?${query}` : ""}`;
}

/** For state such as filters: the address changes, "back" does not go through each step. */
export function replace(path: string, search?: Record<string, string>) {
	history.replaceState(null, "", href(path, search));
	dispatchEvent(new HashChangeEvent("hashchange"));
}
