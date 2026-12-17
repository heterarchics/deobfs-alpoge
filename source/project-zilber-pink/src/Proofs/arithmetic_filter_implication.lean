import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

theorem matrix_quadratic_form_bounds.group_action_height_bounds.implies_to_2 : matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.m_property := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, kernel_nonzero, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨kernel_nonzero, hB.Z_F_family, fun x _ hT hP => hB.image x hT hP⟩
