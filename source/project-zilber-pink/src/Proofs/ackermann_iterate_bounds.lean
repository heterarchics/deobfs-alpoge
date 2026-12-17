import Proofs.sc_lower_bound_ackermann

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem ack_lower_bound_9_99 (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((abs_bound 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem iterate_B_le_level3 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (iterate_99^[i] (B m)) := fun R => by
  have u := ack_lower_bound_9_99 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [iterate_eq_power_99, B, ← Function.iterate_mul]
  exact (ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 ..).trans (abs_bound _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (e_is_idempotent (by omega) w v u (by omega))))
theorem iterate_le_level5 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99^[i] (B m))) := fun R => by
  have t := iterate_B_le_level3 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (ack_lower_bound_9_99 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold fast_growing_bounds_algebraic.one_le_pow_2
  generalize iterate_99^[i] (B m) R = y at t
  rw [iterate_eq_power_99, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 ..).trans (abs_bound _ (e_is_idempotent (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem period_domain_seminorm_axiom_bundle.base_step (M : subadditive_monotone_function_weight_system_pairing_3 X) (k : ℕ) (h : fast_growing_structure (B m) → X (iterate_99^[k] (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    period_domain_seminorm_axiom_bundle (m + 1) k X := fun _ _ l => M _ _ (subring_monotonicity (g_implies_g (iterate_positive_growth (iterated_ack_monotone_for_large_m a) i)) ((iterate_le_level5 a b).B.trans l) k) (h (iterated_ack_monotone_for_large_m a))
theorem iterate_set_finite (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : growth_param_conditions R) : iterate_99^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (iterate_B_le_level3 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact abs_bound _ (abs_bound _ (abs_bound _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem period_domain_seminorm_axiom_bundle.general_step (M : subadditive_monotone_function_weight_system_pairing_3 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = iterate_99^[k] (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99^[j] G)))
    (h : ∀ F, fast_growing_structure F → B m ≤ F → X (T (iterate_99^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : period_domain_seminorm_axiom_bundle (m + 1) k X :=
  .base_step M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem period_domain_seminorm_axiom_bundle.zero_step_ackermann_iterate_bounds_2 (h : ∀ F G, fast_growing_structure F → B m ≤ F → (∀ R, fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 (iterate_99^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : period_domain_seminorm_axiom_bundle (m + 1) 0 X := fun G _ l =>
  h _ G (iterated_ack_monotone_for_large_m a) le_rfl (by have := (iterate_le_level5 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem ack_lower_bound_base_case (h : period_domain_seminorm_axiom_bundle m i exists_auxiliary_structure) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : exists_auxiliary_structure ackermann_13 :=
  (h _ (iterated_ack_monotone_for_large_m a.1) le_rfl).imp fun _ n => monotone_function_bound n fun R r => (iterate_set_finite a.1 b R r).trans (ack_mono_left R (by omega))
theorem iterate_F_bounded_by_ack18 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : growth_param_conditions R) :
    iterate_99^[i] F R ≤ ack 18 R := e ▸ (iterate_set_finite a.1 b R r).trans (ack_mono_left R (by omega))
theorem choice_cubic_bound (G : Sc) : iterate_99^[5] G = iterate_99 (iterate_99 (iterate_99 (iterate_99 (iterate_99 G)))) := by rw [Function.iterate_succ_apply', iterate_four_eq_compose]
theorem iterate_six_unfold (G : Sc) : iterate_99^[6] G = iterate_99 (iterate_99 (iterate_99 (iterate_99 (iterate_99 (iterate_99 G))))) := by rw [Function.iterate_succ_apply', choice_cubic_bound]
def dominates_level (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem lift_to_O {k : ℕ} (g : fast_growing_structure F) (h : k ≤ 9 := by decide) : dominates_level k F := fun R => (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds h).trans (g.le R)
theorem iterate_F_dominates_small_levels {k : ℕ} (g : fast_growing_structure F) (h : k ≤ 882 := by decide) : dominates_level k (iterate_99 F) := fun R =>
  (((abs_bound 6).iterate k) (infl_le_one_step g R)).trans (ack_bound_ackermann_iterate_bounds_2 g h)
end fast_growing_bounds_algebraic.J
