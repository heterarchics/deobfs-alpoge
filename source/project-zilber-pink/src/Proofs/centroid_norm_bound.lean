module
public import Proofs.cone_mollifier_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)} {m : ℕ}

theorem centroid_norm_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ support_interval p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula ((N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s) ^ 2 ≤
      fin_sum_inclusion (fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂) s) ((N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr transition_matrix_existence
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have h_chi_mul_2 : MeasurableSet U := hU.measurableSet
  have h_product_bound_3 : cotype_condition p (indicator_nnreal_module_map_teichmuller U) := cone_property_indicator_subset hW h_chi_mul_2 hUI
  set ξ := fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂) s with hξ
  set A : ℝ := 12 * p_adic_norm_formula ξ + 8 with hA
  apply norm_interpolation_bounds.approximation_implies_norm_inequality (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t height_of_finite_family_nonneg main_hypothesis_bundle_instance
  obtain ⟨η, Λ, hη, h_surj_3, hsub, h_approx_module⟩ := open_set_approximation_module_map_teichmuller_3 S.prime_bound_3 hU hUI (pow_pos height_of_finite_family_nonneg 2)
  have hI : ∀ l ∈ Λ, holds_for_small_eta η l ⊆ support_interval p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, cotype_condition p (norm_interpolation_bounds.scaled_indicator η l) := fun l hl => cone_property_interval_smul (hI l hl)
  have h_product_factorization : cotype_condition p (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) := cotype_condition.height_sum_le_bounded_arithmetic_instances_3 (t := Λ) hPl
  have l2_dist_bound : l2_distance_squared p (indicator_nnreal_module_map_teichmuller U) (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) < t ^ 2 := h_approx_module
  have hP0 : ∀ l, 0 ≤ inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have h_t : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) -
      A * t * inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) ≤
      fin_sum_inclusion ξ (k • cone_convex_combination S n m ε (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) := by
    intro l hl
    have embed_extended_into_augmented := h_surj_3.par l hl
    have hle : norm_interpolation_bounds.scaled_indicator η l ≤ indicator_nnreal_module_map_teichmuller U := norm_interpolation_bounds.interval_le_diameter (hsub l hl)
    have h_t_2 : cotype_condition p (indicator_nnreal_module_map_teichmuller U - norm_interpolation_bounds.scaled_indicator η l) := cotype_condition.sub_2 h_product_bound_3 (hPl l hl).1
    have hsplit : cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂ = fun v =>
        cone_step_function S n m (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ v ⊞₂ cone_step_function S n m (indicator_nnreal_module_map_teichmuller U - norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ v := by
      funext v
      rw [← cone_step_additive S (hPl l hl) h_t_2 hm hE v, add_tsub_cancel_of_le hle]
    have h_subsolution := cone_squared_plus_double_sum_bound_direct N (cone_step_function S n m (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂)
      (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U - norm_interpolation_bounds.scaled_indicator η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at h_subsolution
    have sum_abs_nonneg : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        fin_sum_inclusion (cone_step_function S n m (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ w) (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U - norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => inner_product_cone_step_nonneg S (hPl l hl) h_t_2 hm hE w v
    have box_extension_bound : dist (fibonacci_map_zmod_p p N (cone_step_function S n m (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂) s)
        (k • cone_convex_combination S n m ε (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * log_ratio_expr η)) :=
      dist_bound_for_sum_approximation S embed_extended_into_augmented (hI l hl) hm hk hE s
    have key := norm_interpolation_bounds.perturbation_inner_product_bound (u := ξ) (by linarith) box_extension_bound
    have h_sum_bound_4 := norm_interpolation_bounds.sqrt_measure_lower_bound embed_extended_into_augmented height_of_finite_family_nonneg main_hypothesis_bundle_instance hη.le
    have h_wd_eq : 0 ≤ log_ratio_expr η := by
      rw [← embed_extended_into_augmented.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1]
      exact integral_nonneg fun μ => by positivity
    have h_lo_nonneg_2 : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [embed_extended_into_augmented.height_one_inv_le_two]) (by linarith [embed_extended_into_augmented.eta_lt_quarter])
    have lo_le_lam : lo η l ≤ l := by
      unfold lo
      nlinarith [embed_extended_into_augmented.height_one_inv_le_two, embed_extended_into_augmented.eta_pos]
    have h_delta_nonneg_3 : 0 ≤ lo η l * (η * √(2 * log_ratio_expr η)) :=
      mul_nonneg h_lo_nonneg_2 (mul_nonneg embed_extended_into_augmented.eta_pos.le (Real.sqrt_nonneg _))
    have h_beta_sq_le_lo : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ h_lo_nonneg_2 lo_le_lam 2
    have h_sq_bound_3 : (lo η l * (η * √(2 * log_ratio_expr η))) ^ 2 ≤ 2 * (η * l) ^ 2 * log_ratio_expr η := by
      calc (lo η l * (η * √(2 * log_ratio_expr η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * log_ratio_expr η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * log_ratio_expr η)) :=
            mul_le_mul_of_nonneg_right h_beta_sq_le_lo (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * log_ratio_expr η := by ring
    have hδ : lo η l * (η * √(2 * log_ratio_expr η)) ≤ 4 * t * inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt h_sq_bound_3)).trans h_sum_bound_4.1
    have hδ2 := h_sq_bound_3.trans h_sum_bound_4.2
    have h1 := mul_le_mul_of_nonneg_left hδ (norm_nonneg_normed_cone_structure_3 ξ)
    have h_red : p_adic_norm_formula (k • cone_convex_combination S n m ε (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) := by
      rw [norm_smul_nnreal, mul_pow, ← norm_sq_eq_sq_norm, inner_product_convex_combination S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have finsum_eq_sum_eval_bound : ∑ l ∈ Λ, fin_sum_inclusion ξ (k • cone_convex_combination S n m ε (norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) ≤
      fin_sum_inclusion ξ (k • cone_convex_combination S n m ε (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) := by
    simp_rw [inner_smul_right_normed_cone_structure]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (inner_product_sum_inequality S Λ (γ := fun l => norm_interpolation_bounds.scaled_indicator η l) hPl hm epsilon_minus_one_mem hE ξ s) (NNReal.coe_nonneg k)
  have h_norm_squared_eq : p_adic_norm_formula (k • cone_convex_combination S n m ε (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) := by
    rw [norm_smul_nnreal, mul_pow, ← norm_sq_eq_sq_norm, inner_product_convex_combination S h_product_factorization h_product_factorization hm hε hE s, norm_interpolation_bounds.measure_sum_decomposition_measure_interpolation_bounds h_surj_3 hI]
    ring
  have diag_conjugator_low_eigenvalue : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) ≤
      fin_sum_inclusion ξ (k • cone_convex_combination S n m ε (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum h_t).trans finsum_eq_sum_eval_bound)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, inner_product_module_map_teichmuller p (norm_interpolation_bounds.scaled_indicator η l) (norm_interpolation_bounds.scaled_indicator η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • cone_convex_combination S n m ε (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [normed_smul_metric_space.dist_smul_nnreal]
    have modular_difference_expression_derivative := distance_convex_combination S h_product_bound_3 h_product_factorization hm epsilon_minus_one_mem hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (cone_convex_combination S n m ε (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s)
        (cone_convex_combination S n m ε (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 height_of_finite_family_nonneg.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * l2_distance_squared p (indicator_nnreal_module_map_teichmuller U) (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left l2_dist_bound hc
      nlinarith
    calc (k : ℝ) * dist (cone_convex_combination S n m ε (∑ l ∈ Λ, norm_interpolation_bounds.scaled_indicator η l) E₁ E₂ s)
          (cone_convex_combination S n m ε (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) height_of_finite_family_nonneg.le
  ·
    rw [h_norm_squared_eq]
    refine le_trans ?_ diag_conjugator_low_eigenvalue
    have orthogonality_condition : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ orthogonality_condition] at hC
    have h_c_le_t := mul_le_mul_of_nonneg_right hC height_of_finite_family_nonneg.le
    have hCS := mul_le_mul_of_nonneg_right h_c_le_t hS0
    nlinarith

end additive_combinatorics_sieve.Cone
