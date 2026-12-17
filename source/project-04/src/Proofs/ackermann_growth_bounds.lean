import Proofs.empty_module_15
import Proofs.monotone_iterate_bounds
set_option autoImplicit false
open IntermediateField E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace bounded_ackermann_dependence_framework

namespace ackermann_growth_bounds
theorem A_iterate_bound (m n x : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (n + x) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', show n + 1 + x = n + x + 1 by omega, ack_succ_succ]
    exact ack_mono_right _ ih
theorem pair_satisfies (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]; omega
theorem predicate_closed_under_iterate (k x : ℕ) : hilbert_function_degree_bounds.predicate_closed_under_iterate k x ≤ (ack 3)^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', hilbert_function_degree_bounds.tower_pow_succ]; exact (pair_satisfies _).trans (ack_mono_right _ ih)
theorem linear_map_preserves_reduction (x : ℕ) : 70000 * x + 70000 ≤ (ack 3)^[20] x := by
  have h : ∀ k, 2 ^ k * (x + 1) ≤ (ack 3)^[k] x + 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ack_mono_left ((ack 3)^[k] x) (show 2 ≤ 3 by omega)
      simp only [ack_two] at a
      rw [Function.iterate_succ_apply', pow_succ, mul_right_comm]; omega
  have := h 20
  omega
theorem rank_bound_induction (j x : ℕ) : A j x ≤ ack (j + 4) (70000 * x + 70000) := by
  induction j generalizing x with
  | zero => rw [A_zero_equals_T99, hilbert_function_degree_bounds.T]; exact (predicate_closed_under_iterate _ _).trans ((A_iterate_bound 3 _ _).trans (ack_mono_right _ (by omega)))
  | succ j ih =>
    have s : ∀ y, A j y ≤ (ack (j + 4))^[21] y := fun y => by
      rw [Function.iterate_succ_apply']
      exact (ih y).trans (ack_mono_right _ ((linear_map_preserves_reduction y).trans
        (Monotone.iterate_le_of_le (ack_mono_right 3) (fun z => ack_mono_left z (by omega)) 20 y)))
    have t := Monotone.iterate_le_of_le (A_monotone_effective_complexity_bounds j) s (x + 99) x
    rw [← Function.iterate_mul] at t
    rw [recursive_step_A_succ]
    exact t.trans ((A_iterate_bound _ _ _).trans (ack_mono_right _ (by omega)))
theorem ack5_lower_bound (y : ℕ) : 70000 * (y + 1) + 70000 ≤ ack 5 y ∨ y = 0 := by
  rcases y with _ | y
  · exact .inr rfl
  refine .inl ((linear_map_preserves_reduction _).trans ((A_iterate_bound 3 _ _).trans ?_))
  rw [ack_succ_succ 4 y]
  refine ack_mono_right _ ?_
  have h : ∀ z, 22 + z ≤ ack 5 z := fun z => by
    induction z with
    | zero =>
      have a : ack 5 0 = ack 3 (ack 3 1) := by rw [ack_succ_zero, ack_succ_succ, ack_succ_zero]
      rw [a, ack_three 1, ack_three]; norm_num
    | succ z ih => have := ack_strictMono_right 5 (show z < z + 1 by omega); omega
  have : 22 + y ≤ ack (4 + 1) y := h y
  omega
end ackermann_growth_bounds
theorem ackermann_main_result : bounded_ack_function_family := by
  refine ⟨fun _ _ _ _ => A_monotone_two_args, fun j x => T_bound_by_A_effective_complexity_bounds j, fun j _ _ _ => A_iterate_bound j, fun j x h => (ackermann_growth_bounds.rank_bound_induction j x).trans ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [ack_succ_succ (j + 4) y]
  exact ack_mono_right _ (((ackermann_growth_bounds.ack5_lower_bound y).resolve_right (by omega)).trans (ack_mono_left y (by omega)))
end bounded_ackermann_dependence_framework
