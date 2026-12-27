import { useEffect, useState } from "react";
import { createDbWorker, type WorkerHttpvfs } from "sql.js-httpvfs";
import workerUrl from "sql.js-httpvfs/dist/sqlite.worker.js?url";
import wasmUrl from "sql.js-httpvfs/dist/sql-wasm.wasm?url";

// The only file that knows how the database is reached. sql.js-httpvfs runs SQLite in a
// worker and fetches just the pages a query touches, with HTTP range requests.

let connection: Promise<WorkerHttpvfs> | undefined;

function connect(): Promise<WorkerHttpvfs> {
	connection ??= createDbWorker(
		[{
			from: "inline",
			config: {
				serverMode: "full",
				url: new URL("odbas.db", document.baseURI).href,
				requestChunkSize: 4096, // = PRAGMA page_size in tools/schema.sql
				cacheBust: __DB_VERSION__,
			},
		}],
		new URL(workerUrl, document.baseURI).href,
		new URL(wasmUrl, document.baseURI).href,
	);
	return connection;
}

export type Value = string | number | null;
const cache = new Map<string, Promise<unknown[]>>();

/** Runs a query. The database never changes under us, so results are kept. */
export function query<Row>(sql: string, parameters: Value[] = []): Promise<Row[]> {
	const key = JSON.stringify([sql, parameters]);
	let result = cache.get(key);
	if (!result) {
		result = connect().then(({ db }) => db.query(sql, parameters)) as Promise<unknown[]>;
		result.catch(() => cache.delete(key));
		cache.set(key, result);
	}
	return result as Promise<Row[]>;
}

/** Rows and column names, for the SQL page. */
export async function execute(sql: string): Promise<{ columns: string[]; values: Value[][] } | undefined> {
	const { db } = await connect();
	const results = await db.exec(sql);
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
