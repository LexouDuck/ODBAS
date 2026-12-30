import { createHash } from "node:crypto";
import { existsSync, readFileSync, statSync } from "node:fs";
import react from "@vitejs/plugin-react";
import { defineConfig } from "vite";

const database = "public/odbas.db";
if (!existsSync(database)) {
	throw new Error(`${database} does not exist yet: run \`make db\``);
}

// The browser gets the database in pieces, over as long as the page stays open. Its name must
// change with its content: pieces of two versions, put together, are a damaged database.
const version = createHash("sha256").update(readFileSync(database)).digest("hex").slice(0, 12);
const versioned = `odbas-${version}.db`;

export default defineConfig(({ command }) => ({
	plugins: [
		react(),
		{
			name: "database",
			apply: "build",
			// next to odbas.db, which keeps its name for those who download it
			generateBundle() {
				this.emitFile({ type: "asset", fileName: versioned, source: readFileSync(database) });
			},
		},
	],
	// Relative, so that the site works at /ODBAS/ on GitHub Pages and anywhere else.
	base: "./",
	define: {
		__DB_FILE__: JSON.stringify(command === "build" ? versioned : `odbas.db`),
		__DB_SIZE__: statSync(database).size,
	},
}));
