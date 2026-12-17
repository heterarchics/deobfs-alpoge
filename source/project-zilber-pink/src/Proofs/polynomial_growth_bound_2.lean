import Proofs.ackermann_growth_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.polynomial_growth_bound
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def rho_structure (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem rho_structure.mono (h : rho_structure c f) (l : c ≤ c') : rho_structure c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : growth_param_conditions R)
include B
theorem principal_ideal_pair : rho_structure (A j R) fun x => x := rho_structure.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
theorem sum_of_coefficients (h : a ≤ A j R) : rho_structure (A j R) fun _ => a := rho_structure.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem poly_q_is : rho_structure (A j R) fun _ => 1 := by simpa using sum_of_coefficients B (a := 1) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
theorem p_ne_two_jet_integral_uniqueness : rho_structure (A j R) fun _ => 2 := sum_of_coefficients B (a := 2) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
theorem prime_in_base_ring (p : rho_structure (A j R) f) (q : rho_structure (A j R) g) : rho_structure (A (j + 1) R) fun x => f x + g x := rho_structure.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (gl_scaling_invariance.ad B le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))
theorem pm (p : rho_structure (A j R) f) (q : rho_structure (A j R) g) : rho_structure (A (j + 1) R) fun x => f x * g x := rho_structure.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (gl_scaling_invariance.ad B le_rfl le_rfl)
theorem nat_poly_bound_growth_bound_predicates (p : rho_structure (A j R) f) (h : a ≤ A j R) : rho_structure (A (j + 1) R) fun x => f x ^ a := rho_structure.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (gl_scaling_invariance.filter_mul_step B le_rfl h)
end fast_growing_bounds_algebraic.polynomial_growth_bound
