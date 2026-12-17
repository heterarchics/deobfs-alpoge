import Proofs.ackermann_growth_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def period_domain_seminorm_axiom_bundle (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, fast_growing_structure F → B m ≤ F → X (iterate_99^[i] F)
def subadditive_monotone_function_weight_system_pairing_3 (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem infl_le_one_step (g : fast_growing_structure F) (R : ℕ) : R ≤ F R := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R)
theorem iterated_ack5_le_ack6 (g : fast_growing_structure F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (infl_le_one_step g) h R
theorem operator_increases_value (g : fast_growing_structure F) (R : ℕ) : F R ≤ iterate_99 F R := iterated_ack5_le_ack6 g (a := 1) (by decide) R
theorem g_implies_g_iterated (g : fast_growing_structure F) : fast_growing_structure (iterate_99 F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (operator_increases_value g R)⟩
theorem iterate_positive_growth (g : fast_growing_structure F) (i : ℕ) : fast_growing_structure (iterate_99^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact g_implies_g_iterated h
theorem R_le_iterated_F (g : fast_growing_structure F) (i : ℕ) : F ≤ iterate_99^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (operator_increases_value (iterate_positive_growth g i) R)
theorem to_nat_primrec (g : fast_growing_structure F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (gl_scaling_invariance.tower_law_A (j := 8)).symm).trans_le (g.le R)
theorem second_operator_increases_value (g : fast_growing_structure F) (R : ℕ) : F R ≤ one_le_pow_2 F R := iterated_ack5_le_ack6 g (a := 1) (to_nat_primrec g R) R
theorem g_implies_g (g : fast_growing_structure F) : fast_growing_structure (one_le_pow_2 F) :=
  ⟨fun _ _ h => (iterated_ack5_le_ack6 g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (second_operator_increases_value g R)⟩
theorem abs_bound (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem iterated_ack_monotone_in_m (h : m ≤ m') : B m ≤ B m' := (abs_bound m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem iterated_ack_monotone_for_large_m (h : 6 ≤ m) : fast_growing_structure (B m) := ⟨(abs_bound m).iterate _, iterated_ack_monotone_in_m h⟩
theorem ack_le_bounding_function (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem period_domain_seminorm_axiom_bundle.at (h : period_domain_seminorm_axiom_bundle m i X) (g : fast_growing_structure F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (iterate_99^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (iterate_positive_growth g k) (((iterated_ack_monotone_in_m a).trans l).trans (R_le_iterated_F g k))
theorem period_domain_seminorm_axiom_bundle.sc_from_ack (k : ℕ) (h : ∀ F, fast_growing_structure F → B m ≤ F → X (iterate_99^[k] (iterate_99^[i] F))) : period_domain_seminorm_axiom_bundle m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem period_domain_seminorm_axiom_bundle.Q_a_le_J (h : ∀ F, fast_growing_structure F → B m ≤ F → X (iterate_99 (iterate_99^[i] F))) : period_domain_seminorm_axiom_bundle m (1 + i) X := .sc_from_ack 1 h
theorem period_domain_seminorm_axiom_bundle.bound_qa_le_j_negation_vector_bounds_3 (h : ∀ F, fast_growing_structure F → B m ≤ F → X (iterate_99 (iterate_99 (iterate_99^[i] F)))) : period_domain_seminorm_axiom_bundle m (2 + i) X := .sc_from_ack 2 h
theorem period_domain_seminorm_axiom_bundle.cancellation_mod_three (h : ∀ F, fast_growing_structure F → B m ≤ F → X (iterate_99 (iterate_99 (iterate_99 (iterate_99^[i] F))))) : period_domain_seminorm_axiom_bundle m (3 + i) X := .sc_from_ack 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact abs_bound m h
theorem iterate_eq_power_99 (F : Sc) (i : ℕ) : iterate_99^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, iterate_99, pow_succ, Function.iterate_mul]
theorem power_99_le_ack_succ (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((abs_bound 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem e_is_idempotent (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((gl_scaling_invariance.approx_star x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem iterate_B_le_ack_iterate_3 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (iterate_99^[i] (B m)) := fun R => by
  have u := power_99_le_ack_succ h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [iterate_eq_power_99, B, ← Function.iterate_mul]
  exact (ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 ..).trans (abs_bound _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (e_is_idempotent (by omega) w v u (by omega))))
theorem iterate_B_le_ack_iterate_5 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (one_le_pow_2 (iterate_99^[i] (B m))) := fun R => by
  have t := iterate_B_le_ack_iterate_3 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (power_99_le_ack_succ h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold one_le_pow_2
  generalize iterate_99^[i] (B m) R = y at t
  rw [iterate_eq_power_99, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 ..).trans (abs_bound _ (e_is_idempotent (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem subring_monotonicity (g : fast_growing_structure F) (h : F ≤ G) (k : ℕ) : iterate_99^[k] F ≤ iterate_99^[k] G := by
  rw [iterate_eq_power_99, iterate_eq_power_99]; exact g.mono.iterate_le_of_le h _
theorem period_domain_seminorm_axiom_bundle.one_le_pow_2 (M : subadditive_monotone_function_weight_system_pairing_3 X) (k : ℕ) (h : fast_growing_structure (B m) → X (iterate_99^[k] (one_le_pow_2 (iterate_99^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    period_domain_seminorm_axiom_bundle (m + 1) k X := fun _ _ l => M _ _ (subring_monotonicity (g_implies_g (iterate_positive_growth (iterated_ack_monotone_for_large_m a) i)) ((iterate_B_le_ack_iterate_5 a b).B.trans l) k) (h (iterated_ack_monotone_for_large_m a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : growth_param_conditions R) : iterate_99^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (iterate_B_le_ack_iterate_3 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact abs_bound _ (abs_bound _ (abs_bound _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end fast_growing_bounds_algebraic.J
