import { useEffect, useState } from "react";
import { createDbWorker, type WorkerHttpvfs } from "sql.js-httpvfs";
import workerUrl from "sql.js-httpvfs/dist/sqlite.worker.js?url";
import wasmUrl from "sql.js-httpvfs/dist/sql-wasm.wasm?url";

// The only file that knows how the database is reached. sql.js-httpvfs runs SQLite in a
// worker and fetches just the pages a query touches, with HTTP range requests.

let connection: Promise<WorkerHttpvfs> | undefined;
let retries = 0;

function connect(): Promise<WorkerHttpvfs> {
	connection ??= createDbWorker(
		[{
			from: "inline",
			// The database as a single chunk, numbered 0. The simpler "full" mode asks the server for
			// the length of the file, and fails when the answer is about a compressed version of it,
			// as it is on GitHub Pages. This mode lets us give the length.
			config: {
				serverMode: "chunked",
				urlPrefix: new URL(`${__DB_FILE__}?${retries ? `retry=${retries}&` : ""}chunk=`, document.baseURI).href,
				suffixLength: 1,
				serverChunkSize: __DB_SIZE__,
				databaseLengthBytes: __DB_SIZE__,
				requestChunkSize: 4096, // = PRAGMA page_size in tools/schema.sql
			},
		}],
		new URL(workerUrl, document.baseURI).href,
		new URL(wasmUrl, document.baseURI).href,
	);
	return connection;
}

// SQLite gets its pages one by one. When some of them cannot be had, or belong to another version
// of the file, it says that the file is damaged.
const UNREADABLE = /malformed|not a database|disk I\/O|load http|doXHR|NetworkError|XMLHttpRequest/i;

/** Whether the site has been published again since this page was opened. */
async function outdated(): Promise<boolean> {
	const script = document.querySelector<HTMLScriptElement>("script[type=module][src]");
	const name = script && new URL(script.src).pathname.split("/").at(-1);
	const page = name && await fetch(document.baseURI.split("#")[0], { cache: "no-store" }).then((r) => r.ok ? r.text() : undefined, () => undefined);
	return !!page && !page.includes(name);
}

/** Reloads the page, unless that was just done to no avail. */
function reload(): boolean {
	try {
		if (Date.now() - Number(sessionStorage.getItem("reloaded")) < 60_000) return false;
		sessionStorage.setItem("reloaded", String(Date.now()));
	} catch {
		return false; // without a memory, this could go on forever
	}
	location.reload();
	return true;
}

/** Asks the database. If it cannot be read, tries again from scratch, with the new version of the site if there is one. */
async function ask<T>(question: (connected: WorkerHttpvfs) => Promise<T>): Promise<T> {
	const used = connect();
	try {
		return await question(await used);
	} catch (error) {
		if (!UNREADABLE.test(String(error))) throw error;
		if (await outdated() && reload()) return new Promise(() => {}); // keeps showing "loading"
		if (connection === used) {
			if (retries === 2) throw error;
			retries++;
			connection = undefined;
		}
		return question(await connect());
	}
}

export type Value = string | number | null;
const cache = new Map<string, Promise<unknown[]>>();

/** Runs a query. The database never changes under us, so results are kept. */
export function query<Row>(sql: string, parameters: Value[] = []): Promise<Row[]> {
	const key = JSON.stringify([sql, parameters]);
	let result = cache.get(key);
	if (!result) {
		result = ask(({ db }) => db.query(sql, parameters)) as Promise<unknown[]>;
		result.catch(() => cache.delete(key));
		cache.set(key, result);
	}
	return result as Promise<Row[]>;
}

/** Rows and column names, for the SQL page. */
export async function execute(sql: string): Promise<{ columns: string[]; values: Value[][] } | undefined> {
	const results = await ask(({ db }) => db.exec(sql));
	return results.at(-1) as { columns: string[]; values: Value[][] } | undefined;
}

export async function traffic(): Promise<{ fetched: number; total: number; requests: number } | undefined> {
	const { worker } = await connect();
	const stats = await worker.getStats();
	return stats ? { fetched: stats.totalFetchedBytes, total: stats.totalBytes, requests: stats.totalRequests } : undefined;
}

/** undefined while loading. An error is thrown to the nearest <Failure> boundary. */
export function useQuery<Row>(sql: string, parameters: Value[] = []): Row[] | undefined {
	const key = JSON.stringify([sql, parameters]);
	const [state, setState] = useState<{ key: string; rows?: Row[]; error?: unknown }>({ key });
	useEffect(() => {
		let current = true;
		query<Row>(sql, parameters).then(
			(rows) => current && setState({ key, rows }),
			(error) => current && setState({ key, error }),
		);
		return () => { current = false; };
	}, [key]);
	if (state.key !== key) return undefined;
	if (state.error) throw state.error;
	return state.rows;
}
