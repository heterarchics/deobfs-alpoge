module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.key_estimate
public import Proofs.block_matrix_cone_estimates_2
public import Proofs.pow_exp_main_hypothesis

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_stability_proposition_main_sieve_estimate_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
        ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            dist ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
                  (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
              ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
              C * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r))

theorem dist_squared_bound_via_error_terms {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (s o F : w.A.M.F) {eA eB mod_qn_lift : ℝ}
    (hA : norm_from_origin o ^ 2 ≤ norm_from_origin s ^ 2 + eA) (hB : norm_from_origin s ^ 2 - eB ≤ inner_product_form (o ⊞₂ F) s) (hC : inner_product_form s F ≤ mod_qn_lift) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * mod_qn_lift := by
  have h1 := dist_sq_expansion_normed_cone_structure (s ⊞₂ F) (o ⊞₂ F)
  have h2 := norm_sq_expansion s F
  have h3 := norm_sq_expansion o F
  have h4 := additive_pairing (o ⊞₂ F) s F
  have h5 := additive_pairing F o F
  have reduction_coordinate_height_dichotomy := inner_symm_normed_cone_structure (s ⊞₂ F) (o ⊞₂ F)
  have h7 := inner_symm_normed_cone_structure (o ⊞₂ F) F
  have z_sub_x_ne_zero := norm_sq_eq_sq_norm F
  have h_sub_ne_zero := inner_symm_normed_cone_structure o F
  linarith

theorem main_stability_proposition_main_sieve_estimate_3 : main_stability_proposition_main_sieve_estimate_2 := by
  obtain ⟨c₁, C₁, h₁⟩ := block_matrix_cone_estimates.key_estimate_holds
  obtain ⟨c₂, C₂, h₂⟩ := block_matrix_cone_estimates.main_hypothesis_holds_block_matrix_cone_estimates
  obtain ⟨c₃, C₃, h₃⟩ := block_matrix_cone_estimates.main_hypothesis_proved
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR bounded_section_degree hq₁ hQ hY hl₁ hl₂ hl2 hypothesis_14_2 hypothesis_19 h_witness_13
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_remaining_30 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hl₂' : Real.log integral_fixed_point_structure ≤ US := by
    have := Real.log_nonneg analytic_approx
    have := Real.log_nonneg ((one_le_pow₀ analytic_approx).trans hR.env.t_upper_bound)
    linarith
  have hQi : ∀ index_type_d : ℝ, index_type_d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ index_type_d * (select_dimension : ℝ) ≤ Q := fun index_type_d hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le analytic_approx hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_q3 := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ bounded_section_degree hq₁ hQ₁ hY hl₁ hl₂' hl2 hypothesis_14_2 hypothesis_19 h_witness_13 J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ bounded_section_degree hq₁ hQ₂ hY hl₁ hl₂ hl2 hypothesis_14_2 hypothesis_19 h_witness_13 J ζ hζ v B' Z hU
  have hC := h₃ hN h_remaining_30 bounded_section_degree hq₁ h_q3 hY hl₁ hl₂' hl2 hypothesis_14_2 hypothesis_19 h_witness_13 J ζ hζ v B' Z hU
  clear hY
  have hsq := dist_squared_bound_via_error_terms _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with hM
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  have h_e_le_m : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) omega1_relation
  have valuation_compat_3 : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M + 2 * (C₂ * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M) + 2 * (C₃ * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M := by
    intro d moller_character_formula hd
    have k₁ : C₁ * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M ≤ |C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_e_le_m
    have k₂ : C₂ * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M ≤ |C₂| * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_e_le_m
    have k₃ : C₃ * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M ≤ |C₃| * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_e_le_m
    have hK : (Real.sqrt C' * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M) ^ 2 = C' * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt valuation_compat_3, Real.sq_sqrt omega1_relation]
    have hK0 : 0 ≤ Real.sqrt C' * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M := by positivity
    have modular_difference_expression_derivative : d ^ 2 ≤ (Real.sqrt C' * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M = |C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M +
          2 * (|C₂| * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M) + 2 * (|C₃| * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have h_log_le_linear : d ≤ Real.sqrt C' * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M := by
      nlinarith [modular_difference_expression_derivative, moller_character_formula, hK0]
    exact h_log_le_linear.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_approx_bound_15)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end spectral_character_approximation.main_sieve_estimate
