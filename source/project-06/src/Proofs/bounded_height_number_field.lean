import Proofs.root_height_bound
import Proofs.root_height_descent

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open algebraic_number_theory_minkowski Module

def reduction_mod_p_existence_bezout_approximation_main : Prop := ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, B ≤ k ^ 2 ^ 406 ∧ ∀ (F : Type) [Field F] [NumberField F] (J : ℝ),
  B * number_field_height_complexity F ≤ J → nonzero_element_reduction_property F (Fin 5) (Fin 2) 2 1 k B J

theorem height_bound_constant_leq_complexity (F : Type) [Field F] [NumberField F] : height_bound_constant_def F ≤ number_field_height_complexity F := by
  have h : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55 :=
    le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) (pow_ne_zero _ two_ne_zero)
  exact (add_comm _ _).trans_le (add_le_add le_rfl h)

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
