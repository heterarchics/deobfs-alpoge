import Proofs.algebraic_height_house_bound_3

namespace bounded_height_framework.F
open NumberField

theorem height_inverse_bound_algebraic_height_and_house_bound (hL : good_curve_structure) (F : Type) [Field F] [NumberField F] (y : F) :
    diophantine_approximation_height_bounds.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ diophantine_approximation_height_bounds.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem height_properties_imply_mobius_bound_algebraic_height_and_house_bound_2 : height_properties_imply_mobius_bound_algebraic_height_and_house_bound_3 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have one_add_x_ne_zero : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, h_diff_at_2⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : diophantine_approximation_height_bounds.ht Y ≤ diophantine_approximation_height_bounds.ht X + 3 * Real.log 2 := h_diff_at_2 ▸ height_inverse_bound_algebraic_height_and_house_bound hL F X
  have energy_approx_eq : teichmuller_product X = -(Y ^ 2) + 1 := by
    rw [h_diff_at_2]; simp only [teichmuller_product]; field_simp; ring
  have h_bound_plus_kappa : Y ^ 2 = -(teichmuller_product X) + 1 := by rw [energy_approx_eq]; ring
  have h_r_bound_le_qy : Y + 1 = 2 * (X + 1)⁻¹ := by rw [h_diff_at_2]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [h_r_bound_le_qy]; field_simp; ring
  have h_max_bound_4 : diophantine_approximation_height_bounds.ht X ≤ diophantine_approximation_height_bounds.ht Y + 3 * Real.log 2 := hXY ▸ height_inverse_bound_algebraic_height_and_house_bound hL F Y
  have S := (hL F Y).2.2.2.1
  have independent_set_extension_defect_element := (hL F (-(Y ^ 2))).1
  have derivation_integrality := (hL F (Y ^ 2)).2.2.2.2
  have eval_subst_valuation := (hL F (-(teichmuller_product X))).1
  have gl_lift_valuation_cover := (hL F (teichmuller_product X)).2.2.2.2
  rw [← energy_approx_eq] at independent_set_extension_defect_element
  rw [← h_bound_plus_kappa] at eval_subst_valuation
  constructor <;> linarith

end bounded_height_framework.F
