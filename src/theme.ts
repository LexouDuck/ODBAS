import { useSyncExternalStore } from "react";

// Light or dark: as the device is set, unless the button at the top of the page says otherwise. The theme
// is on <html data-theme>, for style.css. index.html already sets it, before anything is drawn.

export type Theme = "light" | "dark";

const KEY = "theme", device = matchMedia("(prefers-color-scheme: dark)");
const ofDevice = (): Theme => device.matches ? "dark" : "light";

/** The choice is kept from one visit to the next, if the browser allows it. */
function chosen(): Theme | null {
	try {
		const theme = localStorage.getItem(KEY);
		return theme === "light" || theme === "dark" ? theme : null;
	} catch { return null; }
}

const listeners = new Set<() => void>();
const current = () => document.documentElement.dataset.theme as Theme;
function show(theme: Theme) {
	document.documentElement.dataset.theme = theme;
	for (const listener of listeners) listener();
}
const refresh = () => show(chosen() ?? ofDevice());
refresh();
device.addEventListener("change", refresh);
addEventListener("storage", refresh); // another tab

/** To be the same as the device again is to follow it again. */
export function toggleTheme() {
	const theme = current() === "dark" ? "light" : "dark";
	try {
		if (theme === ofDevice()) localStorage.removeItem(KEY);
		else localStorage.setItem(KEY, theme);
	} catch { /* then it lasts until the page is closed */ }
	show(theme);
}

/** The theme that is shown. Whoever draws with the colors of style.css has to draw again when it changes. */
export const useTheme = () => useSyncExternalStore((listener) => {
	listeners.add(listener);
	return () => { listeners.delete(listener); };
}, current);
