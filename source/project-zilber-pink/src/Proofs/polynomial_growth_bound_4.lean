import Proofs.polynomial_growth_bound_2

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.polynomial_growth_bound
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem p_lifts_to_ring (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨gl_scaling_invariance.up p.1 e, p.2⟩
theorem shifted_value (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence ▸ h
variable (B : growth_param_conditions R)
include B
theorem two_pow_le_ack_three : rho_structure (A j R) fun _ => 3 := sum_of_coefficients B (a := 3) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
theorem probability_x {a : ℝ} (h : |a| ≤ R) : rho_structure (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (sum_of_coefficients B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) x p))
theorem growth_bound_extraction (h : rho_structure (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end fast_growing_bounds_algebraic.polynomial_growth_bound
