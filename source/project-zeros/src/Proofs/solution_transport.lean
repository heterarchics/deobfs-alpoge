module
public import Proofs.sieve_parameter_constraints_2
public import Proofs.iterative_construction_props
public import Proofs.iterative_approximation
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence

theorem approximation_data_admissible_function_sieve.solution_transport_equal_query {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) :
    ∃ s' : approximation_data_admissible_function_sieve w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      zmod_equidistribution_main.lwe_rounding_error_bound sc p s.y lo U δ → zmod_equidistribution_main.lwe_rounding_error_bound sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem hypothesis_implies_main_property_gap_condition_sieve_construction (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hL : iterative_approximation_step_admissible_function_sieve hH) : prop_iterative_step := by
  obtain ⟨supported_by_K_only, h_log_le_4⟩ := main_existence_theorem_gap_condition_sieve_construction hH hL
  obtain ⟨nat_matrix_to_real, h_subalgebra_le⟩ := main_existence_bound_gap_condition_sieve_construction
  obtain ⟨cS, hSc⟩ := move_commutes_with_scaling
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := inductive_step_existence_gap_condition_sieve_construction supported_by_K_only nat_matrix_to_real cS (max c₁ (4 * supported_by_K_only + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm h_ball_bound_2 hf hee he0 hG sieve_nonzero_cond h_floor_le mem_map_witness hρ h_e_eq_zero hE hε
    h_o_nonneg ho hq coeff_complex_height_bound hlo h_one_le_lo_cubed hU hδ threshold_bound_indexing_construction h_ne_zero_8 linarith_step hsup special_elem_exists hM S
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (le_max_left _ _)).trans hG
  have epsilon_le_theta : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * supported_by_K_only + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (neg_le_neg (le_max_left _ _))
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) special_elem_exists.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans special_elem_exists.t_upper_bound
  have omega1_relation : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have h_eq_5 : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (power_of_two_from_index 0 e : Λ × Fin (0 + 1) → ℕ) = power_of_two_from_index 0 e' := funext fun α => by simp only [power_of_two_from_index, h_eq_5 α]
    obtain ⟨intermediate_field_existence_inductive_bound_existence, solution_transport_eq⟩ := approximation_data_admissible_function_sieve.solution_transport_equal_query hq' S
    have hD : total_weight_bound_gap_condition_sieve_construction h η 0 f e E ≤ total_weight_bound_gap_condition_sieve_construction h η 0 f e' (E + 1 / Θ) := by
      unfold total_weight_bound_gap_condition_sieve_construction
      simp only [h_eq_5]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨d_j_b_maps_join_SS_to_join_SS, hy2⟩ := approximation_data_admissible_function_sieve.mono (D' := total_weight_bound_gap_condition_sieve_construction h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ h_defect_lower_bound (by norm_num))) omega1_relation) (by have := inv_nonneg.mpr valuation_subring_integral.le; linarith)
      epsilon_le_theta intermediate_field_existence_inductive_bound_existence
    refine ⟨d_j_b_maps_join_SS_to_join_SS, fun h_valuation_iff => ?_⟩
    rw [hy2]
    refine mono_in_U_delta (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (solution_transport_eq _ _ _ _ h_valuation_iff)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have h_eps_le_theta : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg h_cast_nonneg_4.le _)
  have hyp : base_parameter_constraints c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, h_ball_bound_2, hf, hee, he0, hG', sieve_nonzero_cond, h_floor_le, mem_map_witness, hρ, h_e_eq_zero, hE, h_eps_le_theta, h_o_nonneg, ho, hq, coeff_complex_height_bound, hlo, h_one_le_lo_cubed, hU, hδ,
      threshold_bound_indexing_construction, h_ne_zero_8, linarith_step, hsup, special_elem_exists, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, h_finrank_le_s, hV, hF, hsum⟩ := gap_condition_decomposition_bound (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => sieve_nonzero_cond s hs)
  have h_eq_below_m : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h_eq_below_m s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp h_finrank_le_s hsum'
  have h_special_eigenvector_2 := h_log_le_4 N.gap_condition_sieve
  have h_inductive_step := h_subalgebra_le (h_weight_bound_13 := o + sc.T⁻¹ / 4) N.h_sieve_2
  obtain ⟨hK1, hK2, h_one_le_pow_2, residue_ring_hom, h_analytic_at_4, power_bound_9, h_t_pow_le_ceil, h_degree_bound_38, h_le_pow_nine, poly_growth_bound, h_frame_k_nonneg, h_quad_bounds⟩ := N.frame_K_nonneg
  have local_factor_prop : scale_predicate (1 : ℝ≥0) (wrapped_shifted_frequency_grid m f) = wrapped_shifted_frequency_grid m f := by
    funext α j k; simp [scale_predicate]
  obtain ⟨h_eq_subst_admissible, h_valued_nonzero⟩ := approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve local_factor_prop.symm S
  obtain ⟨ad_mul_stays_in_subspace, hy0⟩ := approximation_data_admissible_function_sieve.mono (D' := total_weight_bound_gap_condition_sieve_construction h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) h_eq_subst_admissible
  have weighted_sum_eq_2 : ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * (((L.foldl increment_at e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, h_eq_below_m s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have sieve_card_bound : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl increment_at e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, h_eq_below_m α hα]
    exact N.beta_T_bounds α hα
  obtain ⟨intermediate_field_existence_inductive_bound_existence, solution_transport_eq⟩ := list_composition_main h_special_eigenvector_2 h_inductive_step N.lift_h_nonneg N.h_eta_pos_4 N.hG N.e_zero_is_one h_finrank_le_s hV sieve_card_bound
    (A := 1) (by rw [NNReal.coe_one]; exact N.prime_scaled_bound) le_rfl N.nonneg_D_when_N_zero (by rw [weighted_sum_eq_2]; exact N.h_bound_124)
    N.gap_bound_term h_o_nonneg N.gap_condition (le_max_right _ _) N.gap_bound_expr hK1 hK2 h_analytic_at_4 power_bound_9 h_t_pow_le_ceil h_degree_bound_38 h_one_le_pow_2 residue_ring_hom le_rfl N.gap_condition_bound
    h_le_pow_nine poly_growth_bound h_frame_k_nonneg h_quad_bounds ad_mul_stays_in_subspace
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * small_power_threshold Θ := ⟨_, rfl⟩
  have h_twenty_over_r_lt_a : (A : ℝ) = 1 - 2 * L.sum * (small_power_threshold Θ : ℝ) := by rw [hA]; exact_mod_cast N.cast_subtraction
  have h_poly_coeff_nonneg : 0 < (A : ℝ) := by rw [h_twenty_over_r_lt_a]; linarith [N.prime_scaled_bound]
  have h_result_5 : A ≠ 0 := by intro h0; rw [h0] at h_poly_coeff_nonneg; simp at h_poly_coeff_nonneg
  set κ : ℝ≥0 := A⁻¹ with hκ
  have kappa_a_eq_one : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ h_result_5
  have h_kappa : (κ : ℝ) * (1 - 2 * L.sum * small_power_threshold Θ) = 1 := by rw [← h_twenty_over_r_lt_a]; exact_mod_cast kappa_a_eq_one
  obtain ⟨h_kappa_le_s, -, h_root_height_bound, linear_combination_derivatives_root_height_bounds_3, cubic_polynomial_derivation_existence_localization, box_projection_property, h_box_projection, fU, cubic_derivation_witness⟩ := N.gap_condition_sieve_2 κ h_kappa
  have h_log_height : scale_predicate κ (scale_predicate (1 - 2 * (L.sum : ℝ≥0) * small_power_threshold Θ) (wrapped_shifted_frequency_grid m f)) = wrapped_shifted_frequency_grid m f := by
    funext α j k; simp only [scale_predicate]; rw [← mul_assoc, ← hA, kappa_a_eq_one, one_mul]
  have integral_valued_implies_bounded_denominator : ∀ α : Λ × Fin (m + 1), power_of_two_from_index m (L.foldl increment_at e) α = power_of_two_from_index m e' α := by
    intro α; simp only [power_of_two_from_index, hF]; rw [h_eq_below_m α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have h_log_inverse_eq : ∀ α : Λ × Fin (m + 1), Real.log (power_of_two_from_index m (L.foldl increment_at e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [integral_valued_implies_bounded_denominator]; simp [power_of_two_from_index]
  have h_softplus_cont_diff : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * small_power_threshold Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.prime_scaled_bound]) κ.coe_nonneg
    linarith
  have h_kappa_bound_2 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have scaled_lambda_le : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have h_g3_fixed : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← scaled_lambda_le] at h_g3_fixed
      exact h_g3_fixed.trans (Real.rpow_le_rpow (by positivity) special_elem_exists.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨d_j_b_maps_join_SS_to_join_SS, -, threshold_bound⟩ := hSc (k₀ := 0) (k₁ := log_threshold_exponent η) (lo := lo)
    (U := U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (radius_val := (sc.T ^ 2)⁻¹) κ
    special_elem_exists.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_root_height_bound (zeta_root_condition.mono (by linarith) hsup) N.h_gap_condition_sieve
    (fun α => by rw [h_log_inverse_eq]; exact N.h_gap_condition _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [h_log_inverse_eq]; exact N.zeta_first_n_coords _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.gap_condition_sieve.h_z_lower_bound N.gap_condition_sieve.kappa_z_bound N.gap_condition_sieve.rat (N.gap_bound_term.trans N.gap_condition_sieve.h_sieve_bound_12) N.gap_condition_sieve.card_times_z_le_s1
    (by simpa only [weighted_sum_eq_2] using N.d1_upper_bound_by_hi) (fun α => by rw [h_log_inverse_eq]; exact N.exponent_bound _ (Nat.lt_succ_iff.mp α.2.isLt)) N.gap_condition_bound_2 linarith_step
    (by linarith [hyp.upper_monotone_in_level]) (fun α => by rw [h_log_height]; exact N.midpoint_protocol α) h_kappa_le_s h_kappa_bound_2 Fintype.card_pos intermediate_field_existence_inductive_bound_existence
  obtain ⟨bool_unit_to_optional_bool_elim, h_recursion_snd⟩ := approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve h_log_height d_j_b_maps_join_SS_to_join_SS
  obtain ⟨quad_form_bounds, h_solution_transport⟩ := approximation_data_admissible_function_sieve.solution_transport_equal_query (q' := power_of_two_from_index m e') (funext integral_valued_implies_bounded_denominator) bool_unit_to_optional_bool_elim
  obtain ⟨mono_result, bounded_dependence_2⟩ := approximation_data_admissible_function_sieve.mono (D' := total_weight_bound_gap_condition_sieve_construction h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [weighted_sum_eq_2] using linear_combination_derivatives_root_height_bounds_3) cubic_polynomial_derivation_existence_localization box_projection_property (h_box_projection.trans hc₁) quad_form_bounds
  refine ⟨mono_result, fun h_valuation_iff => ?_⟩
  have h0 : zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate 1 (wrapped_shifted_frequency_grid m f))) ad_mul_stays_in_subspace.y lo U δ := by
    rw [hy0, h_valued_nonzero, local_factor_prop]; exact h_valuation_iff
  have h1 := solution_transport_eq δ h0
  have h2 := threshold_bound _ h1
  rw [← h_recursion_snd, h_log_height] at h2
  have h4 := h_solution_transport _ _ _ _ h2
  rw [← bounded_dependence_2] at h4
  exact mono_in_U_delta fU (cubic_derivation_witness δ hδ) h4

end spectral_character_approximation.subexponential_matrix
