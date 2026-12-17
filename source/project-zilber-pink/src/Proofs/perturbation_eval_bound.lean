module
public import Proofs.admissible_valuation_limit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem perturbation_bound_for_evaluation (N : Finset (OnePoint K)) (z z' : OnePoint K → filtration_structure_filtration_weight_decomposition M) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable)
    (s : OnePoint K) (x : filtration_structure_filtration_weight_decomposition M) {D δ ε ε' : ℝ} (hD : D ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z' ξ) (hn : p_adic_norm_formula ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.box_sum_over_finite_set s) x ≤ ε') :
    dist (limit_of_frobenius_twists p N z s) x ^ 2 ≤
      2 * (p_adic_norm_formula (omega_comap p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * p_adic_norm_formula ξ + 2 * ε' ^ 2 := by
  have hs := (limit_satisfies_property p N z).eval_mod_p_with_shift hξ
  have squared_norm_bound : 0 ≤ p_adic_norm_formula ξ := norm_nonneg_normed_cone_structure_3 ξ
  have total_coeff_degree : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z' ξ - N.card * δ * p_adic_norm_formula ξ ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z ξ := by
    unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
    have hsum : ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (z' v) ξ - ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (z v) ξ ≤ ∑ _v ∈ N, δ * p_adic_norm_formula ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v boolean_component_weight => ?_
      have h1 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v boolean_component_weight
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have last_component_5 : dist (limit_of_frobenius_twists p N z s) x ≤ dist (omega_comap p N z) ξ + ε' := by
    rw [← limit_component_identity p N z s]
    calc dist ((omega_comap p N z).box_sum_over_finite_set s) x ≤ dist ((omega_comap p N z).box_sum_over_finite_set s) (ξ.box_sum_over_finite_set s) + dist (ξ.box_sum_over_finite_set s) x := dist_triangle _ _ _
      _ ≤ dist (omega_comap p N z) ξ + ε' := add_le_add (martingale_type_via_monotone_linear_growth.distance_bound_via_approximation_data_sieve_approximation_bounds_2 _ _ _) hx
  have moller_character_formula : 0 ≤ dist (limit_of_frobenius_twists p N z s) x := dist_nonneg
  have hsq : dist (limit_of_frobenius_twists p N z s) x ^ 2 ≤ (dist (omega_comap p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ moller_character_formula last_component_5 2
  have hcomm : dist ξ (omega_comap p N z) = dist (omega_comap p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (omega_comap p N z) ξ - ε')]

end additive_combinatorics_sieve
