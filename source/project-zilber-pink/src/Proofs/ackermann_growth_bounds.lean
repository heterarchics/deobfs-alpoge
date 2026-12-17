import Proofs.fast_growing_bounds_algebraic

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.gl_scaling_invariance
variable {R a b j k : ℕ}
theorem approx_star (x : ℕ) : x ^ x ≤ ack 6 x := by
  have t : ∀ y, 2 ^ y ≤ ack 3 y := fun y => by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
  have s : x * x ≤ ack 3 x := by
    have : x * x ≤ 2 * 2 ^ x := by
      induction x with
      | zero => simp
      | succ x h => have := @Nat.lt_two_pow_self x; rw [pow_succ]; nlinarith
    have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  exact ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le x).trans_eq (pow_mul ..).symm).trans ((t _).trans ((ack_mono_right 3 s).trans
    ((ack_ack_lt_ack_max_add_two 3 3 x).le.trans (ack_mono_left x (by decide)))))
theorem tower_law_A : A (j + 1) R = ack 6 (A j R) := Function.iterate_succ_apply' ..
theorem A_composition_law_bounded_growth_height_transcendence : A j (A k R) = A (j + k) R := (Function.iterate_add_apply ..).symm
theorem A_monotone_lie_algebra_determinant_bounds (h : j ≤ k) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem base_three_property_automorphism_valuation_transfer (h : a ≤ R) : a ≤ A j R := h.trans (A_monotone_lie_algebra_determinant_bounds (j := 0) j.zero_le)
theorem up (h : a ≤ A j R) (e : j ≤ k := by decide) : a ≤ A k R := h.trans (A_monotone_lie_algebra_determinant_bounds e)
variable (B : growth_param_conditions R)
include B
theorem tower_one_lower_bound : growth_param_conditions (A j R) := base_three_property_automorphism_valuation_transfer B
theorem ring_hom_agreement_on_vanishing_elements (h : a ≤ 65536) : a ≤ A j R := base_three_property_automorphism_valuation_transfer (h.trans B)
theorem nat_poly_bound_growth_bound_predicates (p : a ≤ A j R) (q : b ≤ A j R) : a ^ b ≤ A (j + 1) R :=
  ((Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (ring_hom_agreement_on_vanishing_elements B (by decide)) q)).trans (tower_law_A ▸ approx_star _)
theorem filter_mul_step (p : a ≤ A j R) (q : b ≤ A j R) : a * b ≤ A (j + 1) R :=
  ((Nat.mul_le_mul p q).trans_eq (sq _).symm).trans (nat_poly_bound_growth_bound_predicates B le_rfl (ring_hom_agreement_on_vanishing_elements B (by decide)))
theorem ad (p : a ≤ A j R) (q : b ≤ A j R) : a + b ≤ A (j + 1) R :=
  ((Nat.add_le_add p q).trans_eq (two_mul _).symm).trans (filter_mul_step B (ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)
theorem A_factorial_bound (p : a ≤ A j R) : a.factorial ≤ A (j + 1) R := (Nat.factorial_le_pow a).trans (nat_poly_bound_growth_bound_predicates B p p)
omit B in
theorem A_compose_function_bound {F : ℕ → ℕ} (g : fast_growing_structure F) (h : j ≤ 882) : A j (F R) ≤ iterate_99 F R := by
  have : ∀ i x, A (9 * i) x ≤ F^[i] x := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_composition_law_bounded_growth_height_transcendence]; exact (g.le _).trans (g.mono (h x))
  exact (A_monotone_lie_algebra_determinant_bounds h).trans (this 98 _)
end fast_growing_bounds_algebraic.gl_scaling_invariance
