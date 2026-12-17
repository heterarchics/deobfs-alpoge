module
public import Proofs.teichmuller_cone_independence
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_measure_decomposition
public import Proofs.cone_variance_bounds
public import Proofs.cone_entropy_bound
public import Proofs.cone_partition_approx
public import Proofs.cone_stabilizer_decomposition
public import Proofs.cone_partition_bounds
public import Proofs.cone_partition_bounds_3
public import Proofs.cone_partition_integral
public import Proofs.cone_energy_inequality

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
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem cone_main_existence_bound_cone_evaluation_decomposition_3 (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) :
    ∃ η : linear_recurrence_and_polynomial_bounds p W.M, η.martingale_integrable ∧
      (∀ s : OnePoint (positive_valuation_set p), stabilizer_of_coloring (pair_height_add E₁ E₂) (η.box_sum_over_finite_set s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s)) (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * inner_product_of_Z_up p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → ∀ (v : OnePoint (ZMod p)) (L L' : saturation_set → ZMod (p ^ n)),
        cone_relation E₁ E₂ v L L' →
        inner_product_of_Z_up p n (a + c) C + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
            δ * (√(inner_product_of_Z_up p n a a) + √(inner_product_of_Z_up p n c c)) ≤
          fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L')) η) ∧
      (∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) η) ∧
      (∀ B : partition_block, -lift_sum_formula p n A - lift_sum_formula p n C - δ ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W)) η) ∧
      η.digit_weighted_with_piecewise_gamma ≤ ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (alg_hom_rename : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → saturation_set → ZMod (p ^ n)), (∀ v ∈ N, cone_relation E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (inner_product_of_Z_up p n (lift_to_q_module_via_pi (alg_hom_rename v) + vec_to_int (alg_hom_rename v)) C +
            ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (vec_to_int (alg_hom_rename v) m + ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (ρ (alg_hom_rename v) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p - N.card * δ ≤
        martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p))
          (fun v => mollifier_function_construction S n (lift_to_q_module_via_pi (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
            mollifier_function_construction S n (vec_to_int (alg_hom_rename (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := cone_partition_and_integral_bounds.approximation_error_bound_cone_partition_and_integral_bounds S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := cone_partition_and_integral_bounds.main_lower_bound_cone_partition_and_integral_bounds S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hδ
  obtain ⟨δ₃, h_exp_nonneg, H₃⟩ := cone_partition_and_integral_bounds.lower_bound_on_functional S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hδ
  obtain ⟨energy_inequality, h_energy_inequality, H₄⟩ := cone_partition_and_integral_bounds.cone_main_energy_inequality S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hδ
  have h_delta_prime_bound : 0 < min (min δ₁ δ₂) (min δ₃ energy_inequality) := lt_min (lt_min hδ₁ hδ₂) (lt_min h_exp_nonneg h_energy_inequality)
  obtain ⟨ι, hι, U, hU⟩ := cone_partition_and_integral_bounds.existence_of_good_partition (p := p) hW h_delta_prime_bound (cone_partition_and_integral_bounds.cone_indicator_function p n A C ρ) (cone_partition_and_integral_bounds.cone_function_measurable_bounded hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ energy_inequality) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ energy_inequality) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ energy_inequality) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ energy_inequality) ≤ energy_inequality := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨cone_partition_and_integral_bounds.cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂,
    cone_partition_and_integral_bounds.cone_main_property S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hU,
    cone_partition_and_integral_bounds.cone_pointwise_bound_cone_partition_and_integral_bounds S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hU,
    H₁ _ h_delta_prime_bound h1 ι U hU, H₂ _ h_delta_prime_bound h2 ι U hU,
    cone_partition_and_integral_bounds.cone_nonnegativity S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hU,
    H₃ _ h_delta_prime_bound h3 ι U hU,
    cone_partition_and_integral_bounds.cone_integral_bound_cone_partition_and_integral_bounds S hW hN' hA hC hAC hE lift_to_q_module_via_pi vec_to_int ρ haJ h_extra_7 hρ h_teichmuller_mem formally_smooth_2 hU,
    H₄ _ h_delta_prime_bound h4 ι U hU⟩

end additive_combinatorics_sieve.Cone
