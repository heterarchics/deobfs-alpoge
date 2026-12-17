module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.midpoint_closeness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem closeness_of_approximate_characters (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q b) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (J.Y X) (J'.Y X) ≤ √(energy_difference sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.squared_norm_approx_error_bound w hX
  have h2 := J'.squared_norm_approx_error_bound w hX
  have h3 := J.cross_inner_product_approx w J' hX
  have hd := dist_sq_expansion_normed_cone_structure (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.chain_edge_lengths_positive; have := sc.sc_T_lower_bound; positivity
  unfold energy_difference
  set D := weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n b b - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_nonneg (sc.e * sc.T)
  have h_unit_valuation := Real.sq_sqrt he
  have h_obtain_mid : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem closeness_of_characters_with_smoothness {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc)
    (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (six_condition_conjunction_structure : w.field_sieve_data sc Q b)
    (lie_exp_nilpotent_decomposition : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2)
    {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q b} (hζ : approximation_structure_zmod_equidistribution_main ζ)
    (hζ' : approximation_structure_zmod_equidistribution_main ζ') {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(energy_difference sc.n a b) + √(2 / sc.T + sieve_decay_power sc 2 ^ 2 / 50) := by
  have h1 := hζ.sq_norm_eq_integral_sq X hX
  have h2 := hζ'.sq_norm_eq_integral_sq X hX
  have h3 := closeness_estimate_midpoint hQ pair_second_component hT torsion_character_quotient_representation six_condition_conjunction_structure lie_exp_nilpotent_decomposition h_zeta_pow hζ hζ' hX
  have hd := dist_sq_expansion_normed_cone_structure (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.sc_T_lower_bound; linarith
  have hc : 0 ≤ sieve_decay_power sc 1 := by unfold sieve_decay_power; positivity
  have he : 0 ≤ 2 / sc.T + sieve_decay_power sc 2 ^ 2 / 50 := by positivity
  unfold energy_difference
  set D := weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n b b - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a b with hD
  set E := 2 / sc.T + sieve_decay_power sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_nonneg E
  have h_unit_valuation := Real.sq_sqrt he
  have h_obtain_mid : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end spectral_character_approximation.zmod_equidistribution_main
