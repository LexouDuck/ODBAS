import { useEffect, useRef, type KeyboardEvent, type ReactNode, type RefObject } from "react";

// Moving and zooming a figure, with a mouse, fingers or the keyboard.

export interface Handlers {
	/** By a part of the width and of the height. */
	move: (dx: number, dy: number) => void;
	/** Around a point, from −0.5 to 0.5 in each direction, or around the middle. */
	zoom: (factor: number, x?: number, y?: number) => void;
	reset: () => void;
}

export function useGestures(figure: RefObject<Element | null>, handlers: Handlers): { onKeyDown: (event: KeyboardEvent) => void } {
	const latest = useRef(handlers);
	latest.current = handlers;
	useEffect(() => {
		const element = figure.current as HTMLElement | null;
		if (!element) return;
		const fingers = new Map<number, { x: number; y: number }>();
		const place = (event: MouseEvent) => {
			const box = element.getBoundingClientRect();
			return { x: (event.clientX - box.left) / box.width - 0.5, y: (event.clientY - box.top) / box.height - 0.5 };
		};
		const down = (event: PointerEvent) => {
			if (event.button) return;
			fingers.set(event.pointerId, place(event));
			element.setPointerCapture(event.pointerId);
		};
		const move = (event: PointerEvent) => {
			const before = fingers.get(event.pointerId);
			if (!before) return;
			const after = place(event);
			const other = [...fingers].find(([id]) => id !== event.pointerId)?.[1];
			fingers.set(event.pointerId, after);
			if (other) {
				const { width, height } = element.getBoundingClientRect();
				const distance = (p: { x: number; y: number }) => Math.hypot((p.x - other.x) * width, (p.y - other.y) * height);
				latest.current.zoom(distance(after) / Math.max(distance(before), 1), (after.x + other.x) / 2, (after.y + other.y) / 2);
			}
			const share = fingers.size; // two fingers move the middle between them half as much each
			latest.current.move((after.x - before.x) / share, (after.y - before.y) / share);
		};
		const up = (event: PointerEvent) => { fingers.delete(event.pointerId); };
		// Scrolling the page must not get stuck on a figure, so the wheel is for the one that has the
		// focus. Pinching on a trackpad arrives as a wheel with Ctrl.
		const wheel = (event: WheelEvent) => {
			if (!event.ctrlKey && document.activeElement !== element) return;
			event.preventDefault();
			const { x, y } = place(event);
			latest.current.zoom(Math.exp(-event.deltaY * (event.deltaMode ? 0.05 : event.ctrlKey ? 0.01 : 0.002)), x, y);
		};
		element.addEventListener("pointerdown", down);
		element.addEventListener("pointermove", move);
		element.addEventListener("pointerup", up);
		element.addEventListener("pointercancel", up);
		element.addEventListener("wheel", wheel, { passive: false });
		return () => {
			element.removeEventListener("pointerdown", down);
			element.removeEventListener("pointermove", move);
			element.removeEventListener("pointerup", up);
			element.removeEventListener("pointercancel", up);
			element.removeEventListener("wheel", wheel);
		};
	}, [figure]);
	return {
		onKeyDown: (event) => {
			if (event.ctrlKey || event.metaKey || event.altKey) return;
			const { move, zoom, reset } = handlers;
			const action = {
				ArrowLeft: () => move(0.05, 0), ArrowRight: () => move(-0.05, 0), ArrowUp: () => move(0, 0.05), ArrowDown: () => move(0, -0.05),
				"+": () => zoom(1.25), "=": () => zoom(1.25), "-": () => zoom(0.8), "0": reset,
			}[event.key];
			if (!action) return;
			event.preventDefault();
			action();
		},
	};
}

export function Controls({ zoom, reset, verb, children }: { zoom: (factor: number) => void; reset?: () => void; verb: string; children?: ReactNode }) {
	return (
		<figcaption>
			<button type="button" onClick={() => zoom(1.5)} aria-label="Zoom in">+</button>
			<button type="button" onClick={() => zoom(1 / 1.5)} aria-label="Zoom out">−</button>
			<button type="button" onClick={reset} disabled={!reset}>Reset</button>
			{children}
			<span className="hint for-mouse">Drag to {verb}. Click on it, then scroll, to zoom.</span>
			<span className="hint for-fingers">Drag to {verb}, pinch to zoom.</span>
		</figcaption>
	);
}
