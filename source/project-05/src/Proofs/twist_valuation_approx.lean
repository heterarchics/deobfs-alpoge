module

public import Proofs.simple_func_measurable
public import Proofs.submodule_index_structure
public import Proofs.antitone_translation_bound
import Proofs.step_filtration_convergence
import Proofs.telescoping_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.matrix_step_filtration_foundations
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {N : filtration_pair M} {y : M.F}

def twist_map_composition (N : filtration_pair M) (y : M.F) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : M.F := limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller N.up y N.eval_composed_with_w_nonzero) s

variable (vanishes_on_reals : ∀ a, N.up.C_measure_equals {a} = 0) (fix : twist_map_composition N y (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = y)
include vanishes_on_reals fix

theorem local_contribution (j i : ℕ) :
    good_shift_structure (N.over_of_apply fun a => binomial_coefficient_sequence (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.filtration_from_filtration_pair (Fact.out : p.Prime).ne_zero j
  have compl := fun a => finite_strict_complete_distance.filtration_step_compl N.H_dominates_image (vanishes_on_reals a)
  have valuation_lt_of_unit_mul : ∀ l : ℤ, G.lower_tail_sup l = N.eval_composed_with_w_nonzero.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ((lt l).trans_le (iSup₂_le fun b hb => N.eval_composed_with_w_nonzero.anti (le_of_lt hb))) ?_
    linarith [finite_strict_complete_distance.compl_measure_additivity (compl (l / (p : ℝ) ^ j)), finite_strict_complete_distance.compl_measure_additivity (ge l ▸ G.ker_range_is_compl l)]
  let S : filtration_bounds_and_binomial_weights.full_setup_structure M := ⟨N.up, N.eval_composed_with_w_nonzero, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [valuation_lt_of_unit_mul, mul_one_div]⟩
  have fixed : ∀ e, S.trivial_flag_extended_graph (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := frobenius_manin_step_functions.frobenius_manin_lipschitz T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.eval_composed_with_w_nonzero)
      (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    rwa [frobenius_manin_step_functions.frobenius_manin_eval_eq, frobenius_manin_step_functions.frobenius_manin_frobenius_twist, one_pow, show limit_of_frobenius_twists p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.local_contribution p rfl vanishes_on_reals (v := (1, 1)) (by simp) fixed i β

private theorem valuation_approximation_nontrivial_torsion (D : ℕ) {t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ} (ht : t ≠ 1) :
    witt_congruence_pair ((p : ℝ≥0) ^ D • twist_map_composition N y ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (units_to_order_iso (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.filtration_from_filtration_pair hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).quantize_step 1 0 one_pos
  have step_approx_eq : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, filtration_bounds_and_binomial_weights.shifted_antitone_bound (fun l : ℤ => b.step l) n (G.over_of_apply (binomial_coefficient_sequence (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (-1) (-1) n)) := fun n l => by
    simp only [step_approx_eq, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact local_contribution vanishes_on_reals fix D n _
  have fib : limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (frobenius_manin_step_functions.conditional_on_K_parameters G) b (frobenius_manin_step_functions.step_function_half G)) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = unit_action_on_F (N.tor p D t)⁻¹ b :=
    frobenius_manin_step_functions.frobenius_manin_unit_factorization G (fun a => by rw [step_approx_eq, step_approx_eq, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.tor_coe, fn, Units.val_inv_eq_inv_val])
  rw [twist_map_composition, ← frobenius_manin_step_functions.frobenius_manin_frobenius_twist]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (frobenius_manin_step_functions.frobenius_manin_step_shift (a' := frobenius_manin_step_functions.conditional_on_K_parameters G) (b' := b) (c' := frobenius_manin_step_functions.step_function_half G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, frobenius_manin_step_functions.step_neg_half_eval, ge]
      exact anti _ (ceil r)
    · rw [step, step_approx_eq]
      exact anti _ (ceil r)
    · rw [step, frobenius_manin_step_functions.step_half_eval, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, unit_action_step_eq_mul, unit_smul_step_eval, step_approx_eq, step]
      exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((frobenius_manin_step_functions.frobenius_manin_step_shift (a := frobenius_manin_step_functions.conditional_on_K_parameters G) (b := b) (c := frobenius_manin_step_functions.step_function_half G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (step_function_structure_entropy_decomposition_determinant.anti _ (by linarith)))
    · rw [fib, unit_action_step_eq_mul, unit_smul_step_eval, step_approx_eq, step]
      exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (anti _ (ceil a))
    · rw [step, frobenius_manin_step_functions.step_neg_half_eval, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, step_approx_eq, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, frobenius_manin_step_functions.step_half_eval, lt]
      refine iSup₂_le fun c hc => N.eval_composed_with_w_nonzero.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem valuation_approximation_general_torsion (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    witt_congruence_pair (twist_map_composition N y ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (units_to_order_iso (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact witt_congruence_pair.Le_refl y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := valuation_approximation_nontrivial_torsion vanishes_on_reals fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [unit_smul_step_eval, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, up] at this
    exact this.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [unit_smul_step_eval, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, up] at this
    exact this.trans (step_function_structure_entropy_decomposition_determinant.anti _ (down a))

end entropy_decomposition_determinant.module_map_teichmuller
