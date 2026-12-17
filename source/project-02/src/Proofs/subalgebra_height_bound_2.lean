import Proofs.subalgebra_extension_existence

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure

private theorem monotonicity_of_subalgebra_extension_existence {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : height_bound_for_derivative_data m A h) (hle : h ≤ h') : height_bound_for_derivative_data m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem main_theorem_55 : base_change_and_genus_bound_imply_parameter_shift := by
  intro h_exists_base h_intro_11 g r ε B hg h_approx_update F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨h_char_exists_2, h_log_height_sum⟩ := h_exists_base F E g A
    ((1 + ε) * (sum_log_abs_norm_places (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine monotonicity_of_subalgebra_extension_existence (h_intro_11 E g m (cast_succ_2 A E) _ hg hm h_char_exists_2 (h_log_height_sum (h_approx_update F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_aux_3 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_aux_3]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
