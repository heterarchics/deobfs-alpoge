import Proofs.diophantine_approximation_heights

namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module

private theorem house_degree_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_plus_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem degree_function_properties_hold : degree_function_properties := by
  intro F _ _
  have hd := one_le_one_plus_log_finrank F
  have hD : 1 ≤ 1 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by linarith [house_degree_nonneg F]
  refine ⟨by simp [height_bound_threshold, height_bound_constant_def], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold height_bound_threshold
    linarith [one_le_pow₀ (n := B) hd]
  · unfold auxiliary_bound_gaussian_theta_transformations height_bound_threshold
    ring
  · unfold height_bound_threshold
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
