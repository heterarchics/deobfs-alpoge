import Proofs.algebraic_integer_height_bound

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data

private theorem height_bound_monotone_hahn_series_main_theorems {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : height_bound_condition_height_bound_conjectures_3 m χ h) (hle : h ≤ h') : height_bound_condition_height_bound_conjectures_3 m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem parameter_bound_from_height : parameter_bound_from_height_prop := by
  intro h_exists_base h_intro_37 g n r ε B hg h_approx_update F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨h_char_exists_2, χ', h_c_prime_3, h_log_height_sum⟩ := h_exists_base F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', h_c_prime_3, fun m hm => ?_⟩
  refine height_bound_monotone_hahn_series_main_theorems (h_intro_37 E g n m (cast_succ_2 A E) χ' _ hg hm h_char_exists_2 (h_log_height_sum _ (h_approx_update F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_aux_3 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_aux_3]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
