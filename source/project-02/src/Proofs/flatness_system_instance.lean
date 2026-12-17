import Proofs.flat_solution_system
import Proofs.log_norm_house_bounds
import Proofs.minkowski_bound_hypotheses

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module
open bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds.injective_mapping_existence (house_bound_by_placewise_bound house_bound_lift_growth)

theorem flat_instance_flatness_system_polynomials_and_solution_existence_2 : flat_main_implication_flatness_system_polynomials_and_solution_existence := by
  intro h_finite_dim h_sup_le_sup F _ _ n hn
  obtain ⟨hL, d_pow_ineq, h_constants_bound, -, -⟩ := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F
  unfold bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_log_constant bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_bound_expression_diophantine_approximation_minkowski at h_constants_bound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have tower_degree_lower_bound : (finrank ℚ F : ℝ) * normalized_log_discriminant_algebraic_number_theory_minkowski F = Real.log |(discr F : ℝ)| := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, tower_degree_lower_bound, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨h_main_result_11, h_witness_71, pair_component⟩ := h_sup_le_sup F I (fun _ => Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, h_dist_bound_4, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp h_witness_71
  have hμ : 0 < approximation_constant F := by linarith
  have h_delta_nonneg : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (pair_component (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < approximation_constant F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * approximation_constant F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) with b_def
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hL
    rw [b_def]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : log_house (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * approximation_constant F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    have h := house_bound_lift_growth (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (house_bound_by_placewise_bound (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, b_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (pair_component w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ h_delta_nonneg, fun x => h_finite_dim F n δ x h_dist_bound_4, ?_, ?_⟩
  · unfold m3_bound_coefficient
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * approximation_constant F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
      mul_le_mul_of_nonneg_left h_constants_bound (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * normalized_log_discriminant_algebraic_number_theory_minkowski F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold m3_bound_coefficient
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end bounded_height_framework.Flat
