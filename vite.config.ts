import { createHash } from "node:crypto";
import { existsSync, readFileSync, statSync } from "node:fs";
import react from "@vitejs/plugin-react";
import { defineConfig } from "vite";

const database = "public/odbas.db";
const small = "build/facts.db.gz"; // the same without the proofs, for a site that is published

// The browser gets the database in pieces, over as long as the page stays open. Its name must
// change with its content: pieces of two versions, put together, are a damaged database.
function version(file: string): string {
	if (!existsSync(file)) throw new Error(`${file} does not exist yet: run \`make db\``);
	return createHash("sha256").update(readFileSync(file)).digest("hex").slice(0, 12);
}

export default defineConfig(({ command }) => {
	const published = command === "build";
	const all = published ? `odbas-${version(database)}.db` : "odbas.db", facts = published ? `facts-${version(small)}.db.gz` : "odbas.db";
	return {
		plugins: [
			react(),
			{
				name: "database",
				apply: "build",
				// next to odbas.db, which keeps its name for those who download it
				generateBundle() {
					this.emitFile({ type: "asset", fileName: all, source: readFileSync(database) });
					this.emitFile({ type: "asset", fileName: facts, source: readFileSync(small) });
				},
				// every page needs these two: the browser does not have to wait for the scripts to ask for them
				transformIndexHtml: {
					order: "post",
					handler: (_, { bundle }) => [facts, ...Object.keys(bundle ?? {}).filter((name) => /sql-wasm-browser.*\.wasm$/.test(name))].map((name) => (
						{ tag: "link", attrs: { rel: "preload", href: `./${name}`, as: "fetch", crossorigin: "" }, injectTo: "head" }
					)),
				},
			},
		],
		// Relative, so that the site works at /ODBAS/ on GitHub Pages and anywhere else.
		base: "./",
		define: {
			__DB_FILE__: JSON.stringify(all),
			__DB_SIZE__: statSync(database).size,
			__FACTS_FILE__: JSON.stringify(facts),
		},
	};
});
