// Calculating with complex numbers, to draw functions of them.

export type Complex = [re: number, im: number];

export const add = ([a, b]: Complex, [c, d]: Complex): Complex => [a + c, b + d];
export const mul = ([a, b]: Complex, [c, d]: Complex): Complex => [a * c - b * d, a * d + b * c];
export const inv = ([a, b]: Complex): Complex => [a / (a * a + b * b), -b / (a * a + b * b)];
export const scale = (r: number, [a, b]: Complex): Complex => [r * a, r * b];
export const exp = ([a, b]: Complex): Complex => [Math.exp(a) * Math.cos(b), Math.exp(a) * Math.sin(b)];
export const ln = ([a, b]: Complex): Complex => [Math.log(Math.hypot(a, b)), Math.atan2(b, a)];
export const power = (z: Complex, n: number): Complex => n === 1 ? z : mul(z, power(z, n - 1));
export const root = (z: Complex, n: number): Complex => z[0] || z[1] ? exp(scale(1 / n, ln(z))) : [0, 0];
export const sin = ([a, b]: Complex): Complex => [Math.sin(a) * Math.cosh(b), Math.cos(a) * Math.sinh(b)];
export const cos = ([a, b]: Complex): Complex => [Math.cos(a) * Math.cosh(b), -Math.sin(a) * Math.sinh(b)];
export const tan = (z: Complex): Complex => mul(sin(z), inv(cos(z)));
// sinh(z) = −i sin(i z), and cosh(z) = cos(i z)
export const sinh = ([a, b]: Complex): Complex => { const [x, y] = sin([-b, a]); return [y, -x]; };
export const cosh = ([a, b]: Complex): Complex => cos([-b, a]);
export const tanh = (z: Complex): Complex => mul(sinh(z), inv(cosh(z)));

const LANCZOS = [676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
/** Lanczos approximation. */
export function gamma(z: Complex): Complex {
	if (z[0] < 0.5) return scale(Math.PI, inv(mul(sin(scale(Math.PI, z)), gamma([1 - z[0], -z[1]]))));
	const t: Complex = [z[0] + 6.5, z[1]];
	const sum = LANCZOS.reduce<Complex>((s, c, i) => add(s, scale(c, inv([z[0] + i, z[1]]))), [0.99999999999980993, 0]);
	return mul(scale(Math.sqrt(2 * Math.PI), exp(add(mul([z[0] - 0.5, z[1]], ln(t)), scale(-1, t)))), sum);
}
