import { createHighlighterCore, type LanguageRegistration, type ThemeRegistration } from "shiki/core";
import { createJavaScriptRegexEngine } from "shiki/engine/javascript";
import agda from "shiki/langs/agda.mjs";
import rocq from "shiki/langs/coq.mjs";
import lean from "shiki/langs/lean.mjs";
import sql from "shiki/langs/sql.mjs";
import type { Language } from "./model";

// Loaded on demand, the first time some code is shown.

export interface Token {
	content: string;
	color?: string;
}

// Shiki's grammar is that of the Lean 4 extension of VS Code, which leaves tactics, types and
// operators plain. These come from https://github.com/LexouDuck/SublimeText-Lean (MIT).
const TACTICS = `
	abel abel1 abel_nf abstract absurd ac_change ac_mono ac_refl ac_reflexivity ac_rfl admit aesop aesop_cases
	aesop_cat aesop_cat_nonterminal aesop_destruct_products aesop_split_hyps aesop_subst aesop_unfold all_goals
	any_goals apply apply_assumption apply_auto_param apply_congr apply_ext_lemma apply_fun apply_instance
	apply_mod_cast apply_opt_param apply_rules apply_with array_get_dec assoc_rewrite assume assumption
	assumption' assumption_mod_cast async aux_group₁ aux_group₂ bddDefault beta_reduce bicategory_coherence
	bitwise_assoc_tac borelize bv_decide by_cases by_contra by_contra' by_contradiction cancel_denoms case cases
	cases_matching cases_type casesm category_theory.elementwise_of category_theory.reassoc_of cc change change'
	checkpoint choose clarify classical clear clear' clear_ clear_aux_decl clear_except clear_value coherence
	comp_val compareOfLessAndEq_rfl compute_degree compute_degree_le congr congr' congrm constructor constructorm
	continuity continuity' contradiction contrapose conv conv_lhs conv_rhs convert convert_to dbg_trace
	dec_trivial decide decreasing_tactic decreasing_trivial decreasing_with dedup delta destruct discrete_cases
	done dsimp dunfold eapply econstructor elementwise elide eq_refl equiv_rw equiv_rw_type erewrite erw
	eta_expand eta_reduce eta_struct exact exact_mod_cast exacts exfalso exists existsi ext ext1 extract_goal
	extract_lets fail fail_if_no_progress fail_if_success fapply fconstructor field_simp filter_upwards fin_cases
	find finish first focus frac_tac fsplit fun_prop funext gcongr gcongr_discharger generalize generalize'
	generalize_hyp generalize_proofs generalizes get_elem_tactic get_elem_tactic_trivial grind group guard_expr
	guard_goal_nums guard_hyp guard_hyp_nums guard_target guard_target' h_generalize hint induction infer_instance
	infer_param inhabit injection injections injections_and_clear interval_cases intro intros introv
	isBoundedDefault itauto iterate left lia library_search lift lift_lets liftable_prefixes linarith
	linear_combination linear_combination2 map_tacs mapply match_target measurability measurability' mfld_set_tac
	mod_cases mono monoidal_coherence move_add move_mul native_decide next nlinarith noncomm_ring nontriviality
	norm_cast norm_cast0 norm_fin norm_num norm_num1 nth_rewrite nth_rewrite_lhs nth_rewrite_rhs nth_rw observe
	obtain omega on_goal pi_instance pick_goal polyrith positivity pretty_cases pure_coherence push_cast push_neg
	qify rcases rcongr recover reduce refine refine_lift refine_struct refl reflexivity rel rename rename_bvar
	rename_i rename_var repeat1 replace revert revert_after revert_deps revert_target_deps rewrite rewrite_search
	rfl right ring ring1 ring1_nf ring2 ring_exp ring_nf rintro rotate rotate_left rotate_right rsuffices
	rsufficesI run_tac rw rw_mod_cast rwa safe save scc set show_term simp simp_all simp_all_arith simp_arith
	simp_intro simp_intros simp_result simp_rw simp_wf simpa sizeOf_list_dec skip sleep slice slice_lhs slice_rhs
	slim_check smul_tac solve solve1 solve_by_elim specialize split split_ands split_ifs squeeze_dsimp
	squeeze_scope squeeze_simp squeeze_simpa stop subsingleton subst subst' subst_eqs subst_vars substs
	subtype_instance success_if_fail success_if_fail_with_msg suffices suggest swap swap_var symm symm_saturate
	symmetry tauto tautology tfae tfae_finish tfae_have tidy trace trace_simp_set trace_state trans transitivity
	transport triv trivial trivial' trunc_cases try type_check unelide unfold unfold1 unfold_cases unfold_coes
	unfold_let unfold_projs unhygienic unify_equations unit_interval unreachable use use_discharger
	use_finite_instance whisker_simps whnf with_cases with_panel_widgets with_reducible
	with_reducible_and_instances with_unfolding_all wlog zify
`.trim().split(/\s+/).join("|");
const TYPES = "Bool|Nat|Int|Float|Array|List|Char|String|Option|Thunk|Task|Rat|Complex|Quaternion|ZMod|Padic|PadicInt|Set|ZFSet|And|Empty|Eq|Except|False|Fin|HEq|Or|Prod|Subtype|True|Unit|UInt8|UInt16|UInt32|UInt64|USize";

const leanWithTactics: LanguageRegistration = {
	...lean[0],
	patterns: [
		...lean[0].patterns!,
		{ match: `(?<![\\w.'])(${TACTICS})(?![\\w.'])`, name: "support.function.tactic.lean4" },
		{ match: `(?<![\\w.'])(${TYPES})(?![\\w'])`, name: "support.type.lean4" },
		{ match: "[𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ]", name: "support.type.lean4" },
		{ match: ":=|=>|↦|→|←|↔|[:∀∃λ¬∧∨=≠<>≤≥∣⊆⊂∈∉|·]", name: "keyword.operator.lean4" },
	],
};

// The colors are the variables of style.css, so that they follow the light and dark themes.
const theme: ThemeRegistration = {
	name: "odbas",
	fg: "var(--ink)",
	bg: "transparent",
	settings: [
		{ scope: ["comment"],                                         settings: { foreground: "var(--code-comment)" } },
		{ scope: ["keyword", "storage.modifier"],                     settings: { foreground: "var(--code-keyword)" } },
		{ scope: ["keyword.operator"],                                settings: { foreground: "var(--code-operator)" } },
		{ scope: ["entity.name"],                                     settings: { foreground: "var(--code-name)" } },
		{ scope: ["support.function", "entity.name.function.tactic"], settings: { foreground: "var(--code-tactic)" } },
		{ scope: ["storage.type", "support.type"],                    settings: { foreground: "var(--code-type)" } },
		{ scope: ["constant", "string"],                              settings: { foreground: "var(--code-constant)" } },
		{ scope: ["invalid"],                                         settings: { foreground: "var(--false)" } },
	],
};

const LANGUAGES: Record<string, string> = { lean: "lean", rocq: "coq", agda: "agda", sql: "sql" };
const highlighter = await createHighlighterCore({
	engine: createJavaScriptRegexEngine(),
	langs: [leanWithTactics, rocq, agda, sql],
	themes: [theme],
});

export function highlight(source: string, language: Language | "sql"): Token[][] | undefined {
	const lang = LANGUAGES[language];
	return lang ? highlighter.codeToTokensBase(source, { lang, theme: "odbas" }) : undefined;
}
