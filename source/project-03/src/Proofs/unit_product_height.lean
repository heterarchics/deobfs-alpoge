module
public import Proofs.height_bound_definitions
public import Proofs.normalized_height_finite_places

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem unit_product_height_bound_instance : unit_product_height_bound_height_and_lattice_definitions := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have idempotent_commutes_with_a : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (height_function_properties_main K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, idempotent_commutes_with_a, h2]
  simp

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
