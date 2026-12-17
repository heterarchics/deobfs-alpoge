module
public import Proofs.adjoin_discriminant_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module

theorem single_step_preserves_discriminant_bound : primitive_element_discriminant_bounds := by
  intro G G' left_kernel_of_one_minus_eps g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, nonvanishing_log_representation⟩ := primitive_element_discriminant_bounds.adjoin_finite_set_discriminant_bound (F := F) V hV
  obtain ⟨hg, subgroup_index_finite, hT⟩ := primitive_element_discriminant_bounds.helper_function_ordering left_kernel_of_one_minus_eps (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at nonvanishing_log_representation
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := nonvanishing_log_representation
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast subgroup_index_finite) hDF)
    _ = _ := by ring

end valuation_height_bounds_4.derivation_height_main
