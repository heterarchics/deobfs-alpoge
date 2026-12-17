import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem refined_approximation_transfer_holds : refined_approximation_transfer := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_gaussian_step, fintype_instance⟩ := exists_independent_surjective (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : product_finite_type → ZMod (p ^ j) := fun ω => (P ω).1
  set E : product_finite_type → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : computable_pair_computable_function_closure_5_2 A E = P := rfl
  rw [← hP] at h_gaussian_step fintype_instance
  refine approx_dist_criterion hr.eqv hY.1 h_gaussian_step ?_
  obtain ⟨pi_pow_mem_A, sub_zero_one, h_prob_independence_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_gaussian_step
  have iA : Indep A (computable_pair_computable_function_closure_5_2 E Z) := indep_swap_pair h_prob_independence_2 fintype_instance
  have lift_to_zmod_p_pow : measurable_wrt E (computable_pair_computable_function_closure_5_2 E Z) := sieve_projection_bounds.relation_left_projection _ _
  have h_measurable_2 : measurable_wrt Z (computable_pair_computable_function_closure_5_2 E Z) := sieve_projection_bounds.relation_right_projection _ _
  set X : product_finite_type → ZMod Q := x ∘ Z with hX
  set artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : product_finite_type → ZMod Q := shift_label X (zmod_to_int_lift E) with aeval_sum_elim_eq_2
  set F : W.M.F := l • kernel_quotient_path_construction W artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation with hF
  have h_meas_wrt_2 : measurable_wrt artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation (computable_pair_computable_function_closure_5_2 E Z) := fun ω ω' h => by
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at h
    simp [aeval_sum_elim_eq_2, hX, shift_label, zmod_to_int_lift, h.1, h.2]
  have fa : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) a := hS.fix.mono h_measurable_2
  have main_upper_bound_expression : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) F := cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 ((sub_zero_one.1.computable_pair_computable_function_closure_5_2 hS.loc).pair_is_dependent h_meas_wrt_2)).mono h_meas_wrt_2) l
  have triple_y_one_one_y_inv : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) (a ⊞₂ F) := cond_set_closed_add fa main_upper_bound_expression
  have hYE : Y E = proj_onto_config_range E (a ⊞₂ F) := by
    rw [hY.2 E sub_zero_one (sieve_projection_bounds.indep_trans_left fintype_instance (sieve_projection_bounds.relation_right_projection A E)), construct_equivariant_map]
    refine barycenter_well_defined (fun ω ω' h => by simp [zmod_to_int_lift, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [sieve_projection_bounds.int_lift_rounds_back_mod_q, sieve_projection_bounds.int_lift_rounds_back_mod_q] at this
  have proj : ∀ S : product_finite_type → ZMod (p ^ j), uniform_random_variable S → Indep S (computable_pair_computable_function_closure_5_2 E Z) →
      proj_onto_config_range (computable_pair_computable_function_closure_5_2 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS algebra_map_to_quotient => by
    rw [hYE]
    exact proj_add_independent_left algebra_map_to_quotient lift_to_zmod_p_pow (hr.phi_satisfies_property S uS) (hr.eqv.holds_operator_norm_indicator_properties uS) triple_y_one_one_y_inv
  obtain ⟨-, -, -, ⟨nonvanishing_log_representation, ht, htJ⟩, third_component_3⟩ := hN
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have sigma_zero_result : 0 ≤ J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one sigma_zero_result (by linarith) (by norm_num)
  have h_pow_le_pow_6 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one sigma_zero_result (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_sieve_projection, h_lift_zmod⟩ := sieve_projection_bounds.shift pi_pow_mem_A iA lift_to_zmod_p_pow
  set Rx : product_finite_type → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_config_exists
  obtain ⟨uD, total_index_bound⟩ := sieve_projection_bounds.shift (f := fun ω => -Rx ω) pi_pow_mem_A iA fun ω ω' h => by
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at h
    simp [h_config_exists, h.2]
  set D : product_finite_type → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_shift_result_3, sieve_shift_result⟩ := sieve_projection_bounds.shift (f := fun ω => κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) uD total_index_bound fun ω ω' h => congrArg κ (h_meas_wrt_2 ω ω' h)
  have wrap : probability_x (fun ω => A ω + E ω ≠ D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, zmod_to_int_lift (shift_label X (zmod_to_int_lift E)) ω = zmod_to_int_lift X ω + zmod_to_int_lift E ω → A ω + E ω = D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [zmod_to_int_lift, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_config_exists, aeval_sum_elim_eq_2, hX]
      rw [show ((shift_label (x ∘ Z) (zmod_to_int_lift E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (sieve_projection_bounds.prob_mono_modular_update_probability (B := fun ω => zmod_to_int_lift (shift_label X (zmod_to_int_lift E)) ω ≠ zmod_to_int_lift X ω + zmod_to_int_lift E ω)
      fun ω kernel_nonzero hw => kernel_nonzero (sub ω hw)).trans ?_
    have iX : Indep X (zmod_to_int_lift E) := sieve_projection_bounds.indep_trans_right (sieve_projection_bounds.indep_trans_left fintype_instance.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [computable_pair_computable_function_closure_5_2, zmod_to_int_lift] at h ⊢; rw [h.2]
    refine (small_v_discrepancy_bound hS.pair_AD_satisfies iX (m := m) fun ω => (sieve_projection_bounds.int_lift_abs_le_q E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ j_squared_eq_neg_one.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg sigma_zero_result 5, pow_nonneg sigma_zero_result 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ≤ 1 := by
    refine (equiv_dist_upper_bound hr.eqv (instance_size_le_iff.1 hle) h_sieve_projection h_shift_result_3 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := nonvanishing_log_representation.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have relative_measure_of_cell_submodule : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have polynomial_seventh_power_bound := hr.phi_satisfies_property D uD
  have c2 : r (fun ω => D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ⊞₂ (F ⊞₂ a) := by rw [add2_comm a F]
      _ = (r (fun ω => D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ⊞₂ F) ⊞₂ a :=
          (isometry_and_assoc_independent sieve_shift_result (hr.phi_satisfies_property _ h_shift_result_3) (hr.eqv.holds_operator_norm_indicator_properties h_shift_result_3) main_upper_bound_expression fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, equiv_independent_smoothing_identity hr.eqv hle uD (sieve_projection_bounds.indep_trans_right total_index_bound h_meas_wrt_2)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (isometry_and_assoc_independent total_index_bound polynomial_seventh_power_bound (hr.eqv.holds_operator_norm_indicator_properties uD) main_upper_bound_expression fa).2, add2_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (isometry_and_assoc_independent total_index_bound polynomial_seventh_power_bound (hr.eqv.holds_operator_norm_indicator_properties uD) fa main_upper_bound_expression).2
  have matrix_divisibility_implies_subspace_preservation : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(isometry_and_assoc_independent iA (hr.phi_satisfies_property A pi_pow_mem_A) (hr.eqv.holds_operator_norm_indicator_properties pi_pow_mem_A) fa main_upper_bound_expression).2]
    refine (boxop_contractive_left _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, h_config_exists]
    have := hlo D uD (sieve_projection_bounds.indep_trans_right total_index_bound h_measurable_2)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_sieve_projection h_lift_zmod, ← proj _ pi_pow_mem_A iA, barycenter_well_defined (Z' := computable_pair_computable_function_closure_5_2 A E) (fun ω ω' h => by
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_card_bound_16 := (boxop_contractive_left _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_card_bound_16 ⊢
  linarith

end bounded_height_framework.E.lattice_approximation_construction
