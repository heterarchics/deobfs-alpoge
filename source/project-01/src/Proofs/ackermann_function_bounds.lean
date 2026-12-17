import Proofs.height_bound_dynamical_systems
import Proofs.ackermann_growth_bounds
set_option autoImplicit false

namespace height_bound_dynamical_systems.Z
open MvPolynomial hiding funext
open reduction_valuation_roth E291425 transcendence_bounded_freeness transcendence_bounded_freeness.Y hilbert_function_degree_bounds hilbert_function_degree_bounds.C parametrization_bound_main_framework parametrization_bound_main_framework.Z Matrix
open Module (finrank)
attribute [local irreducible] iterated_power_tower_bounded_height_finiteness

theorem ackermann_bound_via_f {i c : ℕ} {f : ℕ → ℕ} (b : bounded_by_m i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (ack_succ_iterate_lemma _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (iterate_ge_self_approximation_growth_bounds 0 _)).trans (T_k_bound_by_ack6 0 x)))
theorem k_leq (k : ℕ) : k ≤ tag_of k := iterate_W_monotone (Nat.zero_le _) le_rfl
theorem real_inequality_cds {k : ℕ} (h : 2 ≤ k) : (T 50 k * tag_of k + 2) * W (tag_of k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ tag_of (n + 2) := iterate_W_monotone (Nat.zero_le _) le_rfl
  have b : bounded_by_m 5 _ fun x => T 3 (W (tag_of x)) := (ack_growth_step (by omega) 3).comp (bounded_by_m.comp (c := 17) (f := W) (fun x => (ack_base_case_4_17 x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (ack_base_case_4_17.iterate_system (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((T_inequality_via_sum_indices 3 0 (.mul (.add (.mul (.le_of_le_R (T_lower_bound_via_x 0 (growth_bounds_and_global_properties 50 l))) (.le_of_le_R (T_lower_bound_via_x 0 (W_ge_identity _)))) .le_of_le_default) (.le_of_le_R (shifted_iterate_le_self 0 _)))).trans
    (ackermann_bound_via_f b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem real_inequality_cLDS {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (shifted_iterate_le_self 1 _).trans (W_ge_identity (T 1 (ack 7 (m + 3))))
  replace l := l.trans (W_monotone (T_inequality_via_sum_indices 1 0 (.add (.le_of_le_R (T_lower_bound_via_x 0 a)) (.le_of_le_R (shifted_iterate_le_self 0 _))) le_rfl))
  refine ((T_inequality_via_sum_indices 3 0 (.mul (.le_of_le_R (T_lower_bound_via_x 0 w)) (.pow (.le_of_le_R (T_lower_bound_via_x 0 (d.trans (a.trans w)))) (.le_of_le_R (T_lower_bound_via_x 0 l))))).trans
    (ackermann_bound_via_f ((ack_growth_step (by omega) 3).comp (ack_base_case_4_17.comp (ack_growth_step (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end height_bound_dynamical_systems.Z
