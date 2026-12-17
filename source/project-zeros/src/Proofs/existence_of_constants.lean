module

public import Proofs.zmod_tuple_bijections
public import Proofs.shifted_filter_coefficients
public import Proofs.entropy_bound_number_field
public import Proofs.independence_norm_bounds
public import Proofs.group_action_independence
public import Proofs.equidistribution_relabeling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.existence_of_constants_bounding_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem existence_of_constants_bounding : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ X : product_finite_type → lifted_state 𝓔 N, uniform_random_variable X →
      norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have exp_lower_bound : Θ ^ 5000 ≤ sc.T := hS.theta_power_le_threshold
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) exp_lower_bound
  have height_of_finite_family_nonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  have galois_descent_main_group_action_analytic_chart_data : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans exp_lower_bound) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.m_le_r
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.kappa_le_theta_3 (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have nonvanishing_log_representation : Real.log (Fintype.card (ultrametric_germ_davenport (κ := κ) Q)) ≤
      Fintype.card (is_norm_on_R2 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [ultrametric_germ_davenport, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (is_norm_on_R2 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : product_finite_type → ultrametric_germ_davenport (κ := κ) Q, uniform_random_variable (shifted_pair C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj (matrix_word_data.perturbed_element_construction 1 Prod.fst
      (matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))) C X hCX
    unfold project_shifted_filter
    rw [e]
    have hB : uniform_random_variable fun o => shift_by_integer_modulus (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      matrix_word_data.composition_preserves_property_predicate_height_bounds shift_map_is_bijective (shifted_pair C X) hCX
    have hpi := filter_coefficient_and_approximation.approximation_error_bound_filter_coefficient_and_approximation hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle hS J _ hB
    have h_unit_cofactor : uniform_random_variable C := (indep_pair_iff_probabilistic_independence_bounds_3.1 hCX).1
    have hF := prime_weight_entropy_bounds.entropy_bound_by_log_card_prime_weight_entropy_bounds w.A.toadmissible_structure_entropy_decomposition_determinant h_unit_cofactor (Z := C) (fun _ _ h => h)
    have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (ultrametric_germ_davenport (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C)]
    have h_theta_poly_nonzero : ∀ u : w.A.M.F, norm_from_origin (preserves_truncation X u) ≤ norm_from_origin u := by
      intro u
      have h := weighted_triple_approximation.conditional_expectation_is_contraction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) X u 0
      rw [iterated_step.fixed_point_implies_projection_identity (matrix_word_data.zero_fixes_every_X X)] at h
      unfold norm_from_origin
      exact h
    refine (h_theta_poly_nonzero _).trans ((zmod_equidistribution_main.independence_norm_misc.norm_subadditive_norm_group_action_properties _ _).trans ?_)
    rw [norm_smul_nnreal, NNReal.coe_one, one_mul]
    have h_dist_bound_27 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_by_integer_modulus (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_by_integer_modulus (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ≤ _
    linarith
  · unfold project_shifted_filter
    show norm_from_origin (approximation_data_field_sieve_construction.conditional_operator _ X) ≤ _
    rw [approximation_data_field_sieve_construction.conditional_operator, dif_neg hC]
    simpa using height_of_finite_family_nonneg

end spectral_character_approximation.Filter.existence_of_constants_bounding_2

end
