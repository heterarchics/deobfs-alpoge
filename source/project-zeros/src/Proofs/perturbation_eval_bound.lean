module
public import Proofs.admissible_valuation_limit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem perturbation_bound_for_evaluation (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable)
    (s : OnePoint K) (x : weight_support_and_adic_conditions M) {D δ ε ε' : ℝ} (hD : D ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N z' ξ) (hn : norm_from_origin ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.support_pair s) x ≤ ε') :
    dist (limit_of_frobenius_twists p N z s) x ^ 2 ≤
      2 * (norm_from_origin (complex_place_gaussian_factor p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * norm_from_origin ξ + 2 * ε' ^ 2 := by
  have hs := (limit_satisfies_property p N z).energy_minimizer_inequality hξ
  have squared_norm_bound_2 : 0 ≤ norm_from_origin ξ := norm_nonneg_normed_cone_structure_3 ξ
  have total_coeff_degree : martingale_type_via_monotone_linear_growth.divisibility_relation N z' ξ - N.card * δ * norm_from_origin ξ ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N z ξ := by
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation
    have hsum : ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension v (z' v) ξ - ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension v (z v) ξ ≤ ∑ _v ∈ N, δ * norm_from_origin ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v boolean_component_weight => ?_
      have h1 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v boolean_component_weight
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have last_component_7 : dist (limit_of_frobenius_twists p N z s) x ≤ dist (complex_place_gaussian_factor p N z) ξ + ε' := by
    rw [← limit_component_identity p N z s]
    calc dist ((complex_place_gaussian_factor p N z).support_pair s) x ≤ dist ((complex_place_gaussian_factor p N z).support_pair s) (ξ.support_pair s) + dist (ξ.support_pair s) x := dist_triangle _ _ _
      _ ≤ dist (complex_place_gaussian_factor p N z) ξ + ε' := add_le_add (martingale_type_via_monotone_linear_growth.projection_distance_contraction _ _ _) hx
  have moller_character_formula : 0 ≤ dist (limit_of_frobenius_twists p N z s) x := dist_nonneg
  have hsq : dist (limit_of_frobenius_twists p N z s) x ^ 2 ≤ (dist (complex_place_gaussian_factor p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ moller_character_formula last_component_7 2
  have hcomm : dist ξ (complex_place_gaussian_factor p N z) = dist (complex_place_gaussian_factor p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (complex_place_gaussian_factor p N z) ξ - ε')]

end additive_combinatorics_sieve
