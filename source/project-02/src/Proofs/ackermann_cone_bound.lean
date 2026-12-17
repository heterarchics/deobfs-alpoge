import Proofs.cone_iterate_frames
import Proofs.ackermann_growth_bounds_5
import Proofs.roth_height_bound_3

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

theorem cone_bound_by_ack_iterate (g : ℕ) : height_bound_roth_theorem.error_schedule_g g ≤ (ack 4)^[5] g := by
  refine (helper_function_bounded_by_ack4 5 _).trans ?_
  have step_2a5_reduction : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact step_2a5_reduction _ (ack_mono_right 4) ackermann4_lower_bound

theorem cone_frames_ackermann_bound (e : reduction_axioms.valuation_subring_axioms) (p : Cone.valuation_subring_axioms) (frames : height_bound_roth_theorem.height_bound_conjunction_for_g) :
    cone_system_growth_condition fun s => ack 18 (s + 5) :=
  cone_ten_iterate_bound e p ackermann4_iterate5_property cone_bound_by_ack_iterate frames.1 _ fun g =>
    ((ackermann4_iterate5_property.iterate_f_omega_monotone 10 1 g).trans (ackermann4_iterate5_to_ackermann16 g)).trans (ack_mono_left _ (by norm_num))

end bounded_height_framework.height_bound_conjectures_2.Cone
