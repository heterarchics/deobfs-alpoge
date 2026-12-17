module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.mean_square_bounds
public import Proofs.sqrt_sum_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def key_estimate_prop : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
        ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            norm_from_origin ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z) ^ 2 ≤ norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 + C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)

theorem key_estimate_holds : key_estimate_prop := by
  obtain ⟨closure_weighted_set, hU⟩ := mean_square_bounds.uniform_mean_square_bound
  obtain ⟨c, group_action_orbit_separation, hL⟩ := sum_bound_with_box_decomposition.main_sum_bound_with_box_decomposition
  refine ⟨c, max closure_weighted_set 0 + max group_action_orbit_separation 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result J ζ hζ
    v B' Z h_omega_bound_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1)
  have hq : sc.T ^ group_action_orbit_separation * select_dimension ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le analytic_approx (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _))))
    (Nat.cast_nonneg _)) h3
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h_omega_bound_2
  have bound_monotone_exponent := hU hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle hR.env.size_le_t_pow ζ hζ (some (three_point_finset v)) Z one_point_weighted_sum_probabilistic_independence_bounds
  have ideal_restriction_norm_bound := hL hN hR h1 h2 hq h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result J v B' Z h_omega_bound_2
  have he : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) := by positivity
  have h_approx_13 : closure_weighted_set * (zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)) ≤
      max closure_weighted_set 0 * (zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  have orbit_separation_2 : group_action_orbit_separation * (zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)) ≤
      max group_action_orbit_separation 0 * (zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  nlinarith [bound_monotone_exponent, ideal_restriction_norm_bound, h_approx_13, orbit_separation_2]

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates
