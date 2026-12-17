module

public import Proofs.measurable_function_basics
public import Proofs.submodule_index_structure
public import Proofs.step_function_translation_bound
import Proofs.ternary_op_onepoint
import Proofs.riemann_sum_norm_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.matrix_step_filtration_foundations
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M} {y : M.F}

def twist_map_composition (N : filtration_pair M) (y : M.F) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : M.F := limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function N.up y N.eval_composed_with_w_nonzero) s

variable (zeta_vanishes_on_singleton : ∀ a, N.up.pushforward_measure {a} = 0) (fix : twist_map_composition N y (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = y)
include zeta_vanishes_on_singleton fix

theorem local_contribution (j i : ℕ) :
    rmk_exp_scaling (N.of_Over_pair fun a => binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) i (floor_scaled_power_filtration_pair_tov_chain p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, bilinear_form_neg_left, independent_on_Z, hlt⟩ := N.existence_of_graded_object (Fact.out : p.Prime).ne_zero j
  let S : filtration_bounds_and_binomial_weights.extension_data_probabilistic_independence_bounds_3 M := ⟨N.up, N.eval_composed_with_w_nonzero, y, G, 1 / (p : ℝ) ^ j,
    fun a => finite_strict_complete_distance.step_compl N.top_relation (zeta_vanishes_on_singleton a), fun i => by rw [independent_on_Z i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.eval_composed_with_w_nonzero.step b) :=
        N.top_relation.neg_relation_step_sup_compl _
      refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (iSup₂_le fun b hb => N.eval_composed_with_w_nonzero.anti hb.le) ?_
      linarith [finite_strict_complete_distance.rank_add_rank_eq_total_of_compl c,
        finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (finite_strict_complete_distance.step_compl N.top_relation (zeta_vanishes_on_singleton (i / (p : ℝ) ^ j)))]⟩
  rw [twist_map_composition] at fix
  intro β
  have h : (y.step β).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.local_contribution p rfl zeta_vanishes_on_singleton (v := (1, 1)) (by simp) (fun e T => by
      have := frobenius_manin_step_functions.eval_triv_three_lipschitz T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.eval_composed_with_w_nonzero) (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
      rwa [frobenius_manin_step_functions.eval_triv_three_frobenius, one_pow, fix, frobenius_manin_step_functions.eval_triv_three_eq_pair T] at this) i β
  rwa [bilinear_form_neg_left, mul_one_div] at h
private theorem ultrametric_scalar_mul (D : ℕ) {t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ} (ht : t ≠ 1) :
    corner_distance_structure ((p : ℝ≥0) ^ D • twist_map_composition N y ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
      (units_to_order_iso_sub (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_nonneg_26 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have matrix_def : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, bilinear_form_neg_left, independent_on_Z, hlt⟩ := N.existence_of_graded_object hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).quantize_step 1 0 one_pos, fun a => by simp⟩
  have fib := frobenius_manin_step_functions.eval_triv_three_eq_torsion G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [bilinear_form_neg_left, hb, Int.ceil_intCast, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_nonneg_26, matrix_def]
      exact (local_contribution zeta_vanishes_on_singleton fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, filtration_pair.tor_coe, bilinear_form_neg_left]; simp)
  rw [twist_map_composition, ← frobenius_manin_step_functions.eval_triv_three_frobenius]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [units_action_step_commutes]
  · refine (frobenius_manin_step_functions.eval_triv_three_step_shift (a' := frobenius_manin_step_functions.step_function_neg_half G) (b' := b) (c' := frobenius_manin_step_functions.step_function_half G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_nonneg_26, frobenius_manin_step_functions.forward_step_eq_ceil, independent_on_Z, matrix_def]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact step_function_structure_entropy_decomposition_determinant.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_nonneg_26, frobenius_manin_step_functions.backward_step_eq_one_minus_ceil, hlt, sub_zero, matrix_def]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, equiv_step_commutes, hb]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (step_function_structure_entropy_decomposition_determinant.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((frobenius_manin_step_functions.eval_triv_three_step_shift (a := frobenius_manin_step_functions.step_function_neg_half G) (b := b)
      (c := frobenius_manin_step_functions.step_function_half G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (step_function_structure_entropy_decomposition_determinant.anti _ (by linarith)))
    · rw [fib, equiv_step_commutes, hb]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (step_function_structure_entropy_decomposition_determinant.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_nonneg_26, frobenius_manin_step_functions.forward_step_eq_ceil, independent_on_Z, matrix_def, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact step_function_structure_entropy_decomposition_determinant.anti _ (Int.le_ceil r)
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_nonneg_26, frobenius_manin_step_functions.backward_step_eq_one_minus_ceil, hlt, matrix_def]
      exact iSup₂_le fun c hc => N.eval_composed_with_w_nonzero.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem torque_bound_general_torsion (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    corner_distance_structure (twist_map_composition N y ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (units_to_order_iso_sub (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact corner_distance_structure.norm_self_le y (by positivity)
  have h_nonneg_26 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := ultrametric_scalar_mul zeta_vanishes_on_singleton fix D ht
  refine corner_distance_structure.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [units_action_step_commutes, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_nonneg_26, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end entropy_decomposition_determinant.module_map_teichmuller
