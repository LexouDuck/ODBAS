import { createHash } from "node:crypto";
import { existsSync, readFileSync, statSync } from "node:fs";
import react from "@vitejs/plugin-react";
import { defineConfig } from "vite";

const database = "public/odbas.db";
if (!existsSync(database)) {
	throw new Error(`${database} does not exist yet: run \`make db\``);
}

export default defineConfig({
	plugins: [react()],
	// Relative, so that the site works at /ODBAS/ on GitHub Pages and anywhere else.
	base: "./",
	define: {
		// The browser caches pieces of the database. Its URL must change with its content, or
		// pieces of two versions get mixed.
		__DB_VERSION__: JSON.stringify(createHash("sha256").update(readFileSync(database)).digest("hex").slice(0, 12)),
		__DB_SIZE__: statSync(database).size,
	},
});
