module

public import Proofs.lift_extension_structure_2

import Proofs.modular_pair_small_primes

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (predicate_monotone_in_radius_v2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}
  [W.IsDense]

variable {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {G' q x : divisibility_structure W (j + 1)}

include h hG

theorem lift_convex_combination_lift_interpolation_and_zmod_reduction_3 (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_3 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (valuation_lift_structure.lift_zero_scalar (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem lift_pairing_formula_lift_interpolation_and_zmod_reduction (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : proper_analytic_action_data E) : fin_sum_inclusion ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * log_ratio_expr η := by
  have i : ∫ μ, ((α • interval_indicator_probabilistic_independence_bounds_3 η l) μ * (α' • interval_indicator_probabilistic_independence_bounds_3 η l) μ : ℝ) ∂inverse_measure_on_Ico p =
      α * α' * log_ratio_expr η := by
    rw [← h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  rw [(lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα).invariant_2 h hG (lift_convex_combination_lift_interpolation_and_zmod_reduction_3 h hG hG' hα') hE, i]
  push_cast; ring

theorem q_norm_bound (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : proper_analytic_action_data E) :
    p_adic_norm_formula (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (min_gap_nnreal η l μ * min_gap_nnreal η l μ : ℝ) ∂inverse_measure_on_Ico p ≤
      ∫ μ, (l / 8) ^ 2 * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) ∂inverse_measure_on_Ico p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1]; linarith [h.eta_pos, h.le_good_regime_parameter_bounds.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.le_smul_product_mmf_pairing μ
    rcases eq_zero_or_pos (min_gap_nnreal η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (min_gap_nnreal η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.eta_lt_quarter, h.height_one_inv_le_two])
      simpa [interval_indicator_probabilistic_independence_bounds_3, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1] at ψ
  have wpos : 0 ≤ log_ratio_expr η := by linarith [h.eta_pos, h.le_good_regime_parameter_bounds.1]
  have sq : p_adic_norm_formula (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.eta_lt_quarter, h.height_one_inv_le_two]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.eta_pos, h.height_one_inv_le_two]) a).trans_eq (by ring)
    have B : (j : ℝ) * log_ratio_expr η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.le_good_regime_parameter_bounds.2.1, h.eta_lt_quarter]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← norm_sq_eq_sq_norm,
      hq.invariant_2 h hG hq hE, modular_pair_constructions.formula_modular_pair_constructions_5 h]
    nlinarith [h.height_one_inv_le_two, ψ, h.le_good_regime_parameter_bounds.2.1, h.eta_lt_quarter]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.height_one_inv_le_two; positivity) sq

theorem exists_indicator_lift (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') (hx : x = lift_one_plus G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ holds_for_small_eta η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.lift_one_one h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [interval_indicator_probabilistic_independence_bounds_3, holds_for_small_eta, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem lift_indicator_equality (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : holds_for_small_eta η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    is_nonpositive_on_special_set (fibonacci_map_zmod_p p (small_primes_finset p) (scaled_ker_projection x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    predicate_monotone_in_radius_v2 W (scaled_length η l)
                                    (fibonacci_map_zmod_p p (small_primes_finset p) (scaled_ker_projection x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      scaled_ker_projection q (fun E => eigendecomposition_data η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.lift_factorization_through_quotient h hG hS hA hx
  refine ⟨by simpa using (hx.lift_cardinality_bound h hG hE (small_primes_finset p) (modular_pair_constructions.special_set_card_three_modular_pair_constructions_3 h).ge
    (modular_pair_constructions.six_not_in_special_set_modular_pair_constructions_3 h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, scaled_ker_projection, scaled_ker_projection, hq'.lift_ae_eq_implies_eq h hG hq (ae_eq_refl _) (single_update_comb_eq hE _).1.prod_fst_x]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation
