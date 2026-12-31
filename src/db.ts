import { useEffect, useState } from "react";
import initSqlJs, { type Database } from "sql.js";
import smallWasmUrl from "sql.js/dist/sql-wasm-browser.wasm?url";
import { createDbWorker, type WorkerHttpvfs } from "sql.js-httpvfs";
import workerUrl from "sql.js-httpvfs/dist/sqlite.worker.js?url";
import wasmUrl from "sql.js-httpvfs/dist/sql-wasm.wasm?url";

// The only file that knows how the database is reached, in one of two ways:
//
// - All that the pages are made of, apart from the proofs, is in a small file. It is fetched whole, and
//   then each question is answered at once.
// - The whole database has the proofs too, and is about four times as big. sql.js-httpvfs runs SQLite
//   in a worker and fetches just the pages a query touches, with HTTP range requests, one by one.

/** The database without the proofs. */
async function openFacts(retry: number): Promise<Database> {
	const [sqlite, file] = await Promise.all([
		initSqlJs({ locateFile: () => new URL(smallWasmUrl, document.baseURI).href }),
		fetch(new URL(`${__FACTS_FILE__}${retry ? `?retry=${retry}` : ""}`, document.baseURI)).then(async (response) => {
			if (!response.ok) throw new Error(`load http ${response.status}`);
			return new Uint8Array(await response.arrayBuffer());
		}),
	]);
	// some servers say that it is compressed, and then the browser has already undone it
	const compressed = file[0] === 0x1f && file[1] === 0x8b;
	return new sqlite.Database(compressed ? await decompress(file) : file);
}
const decompress = async (file: Uint8Array<ArrayBuffer>) =>
	new Uint8Array(await new Response(new Blob([file]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());

/** The whole database. */
function openAll(retry: number): Promise<WorkerHttpvfs> {
	return createDbWorker(
		[{
			from: "inline",
			// The database as a single chunk, numbered 0. The simpler "full" mode asks the server for
			// the length of the file, and fails when the answer is about a compressed version of it,
			// as it is on GitHub Pages. This mode lets us give the length.
			config: {
				serverMode: "chunked",
				urlPrefix: new URL(`${__DB_FILE__}?${retry ? `retry=${retry}&` : ""}chunk=`, document.baseURI).href,
				suffixLength: 1,
				serverChunkSize: __DB_SIZE__,
				databaseLengthBytes: __DB_SIZE__,
				requestChunkSize: 4096, // = PRAGMA page_size in tools/schema.sql
			},
		}],
		new URL(workerUrl, document.baseURI).href,
		new URL(wasmUrl, document.baseURI).href,
	);
}

// SQLite gets its pages one by one. When some of them cannot be had, or belong to another version
// of the file, it says that the file is damaged.
const UNREADABLE = /malformed|not a database|disk I\/O|load http|doXHR|NetworkError|XMLHttpRequest|Failed to fetch|Load failed/i;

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

/** Asks one of the databases, that is only opened for the first question. If it cannot be read, tries
 *  again from scratch, with the new version of the site if there is one. */
function askable<Connection>(open: (retry: number) => Promise<Connection>) {
	let connection: Promise<Connection> | undefined, retries = 0;
	const connect = () => connection ??= open(retries);
	return async <T>(question: (connected: Connection) => T | Promise<T>): Promise<T> => {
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
	};
}
const askFacts = askable(openFacts);
const askAll = askable(openAll);

/** Where a question is asked: `all` has the proofs too, but takes longer. */
export type Extent = "facts" | "all";

export type Value = string | number | null;
const cache = new Map<string, Promise<unknown[]>>();

/** Runs a query. The database never changes under us, so results are kept. */
export function query<Row>(sql: string, parameters: Value[] = [], extent: Extent = "facts"): Promise<Row[]> {
	const key = JSON.stringify([sql, parameters, extent]);
	let result = cache.get(key);
	if (!result) {
		result = extent === "all" ? askAll(({ db }) => db.query(sql, parameters)) as Promise<unknown[]> : askFacts((db) => rowsOf(db, sql, parameters));
		result.catch(() => cache.delete(key));
		cache.set(key, result);
	}
	return result as Promise<Row[]>;
}

function rowsOf(db: Database, sql: string, parameters: Value[]): unknown[] {
	const statement = db.prepare(sql, parameters);
	try {
		const rows = [];
		while (statement.step()) rows.push(statement.getAsObject());
		return rows;
	} finally {
		statement.free();
	}
}

/** Rows and column names, for the SQL page. */
export async function execute(sql: string): Promise<{ columns: string[]; values: Value[][] } | undefined> {
	const results = await askAll(({ db }) => db.exec(sql));
	return results.at(-1) as { columns: string[]; values: Value[][] } | undefined;
}

export async function traffic(): Promise<{ fetched: number; total: number; requests: number } | undefined> {
	const stats = await askAll(({ worker }) => worker.getStats());
	return stats ? { fetched: stats.totalFetchedBytes, total: stats.totalBytes, requests: stats.totalRequests } : undefined;
}

/** undefined while loading. An error is thrown to the nearest <Failure> boundary. */
export function useQuery<Row>(sql: string, parameters: Value[] = [], extent: Extent = "facts"): Row[] | undefined {
	const key = JSON.stringify([sql, parameters, extent]);
	const [state, setState] = useState<{ key: string; rows?: Row[]; error?: unknown }>({ key });
	useEffect(() => {
		let current = true;
		query<Row>(sql, parameters, extent).then(
			(rows) => current && setState({ key, rows }),
			(error) => current && setState({ key, error }),
		);
		return () => { current = false; };
	}, [key]);
	if (state.key !== key) return undefined;
	if (state.error) throw state.error;
	return state.rows;
}
