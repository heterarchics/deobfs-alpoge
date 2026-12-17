import Proofs.iterated_tower_growth
set_option autoImplicit false

namespace hilbert_function_degree_bounds.Q
def predicate_closed_under_iterate (k x : ℕ) : ℕ := x ^ 2 ^ k
def growth_param_conditions (R : ℕ) : Prop := 65536 ≤ R
theorem tower_pow_succ (k x : ℕ) : predicate_closed_under_iterate (k + 1) x = predicate_closed_under_iterate k x * predicate_closed_under_iterate k x := by rw [predicate_closed_under_iterate, predicate_closed_under_iterate, pow_succ, pow_mul, sq]
theorem tower_pow_compose (a b x : ℕ) : predicate_closed_under_iterate a (predicate_closed_under_iterate b x) = predicate_closed_under_iterate (a + b) x := by rw [predicate_closed_under_iterate, predicate_closed_under_iterate, predicate_closed_under_iterate, ← pow_mul, ← pow_add, add_comm]
theorem tower_pow_monotone {a b : ℕ} (h : a ≤ b) (x : ℕ) : predicate_closed_under_iterate a x ≤ predicate_closed_under_iterate b x :=
  monotone_nat_of_le_succ (f := fun k => predicate_closed_under_iterate k x) (fun k => (Nat.le_mul_self _).trans_eq (tower_pow_succ k x).symm) h
theorem iterate_ge_self_approximation_growth_bounds (k x : ℕ) : x ≤ predicate_closed_under_iterate k x := Nat.le_self_pow (by positivity) x
theorem mono_right_2 (k : ℕ) {x y : ℕ} (h : x ≤ y) : predicate_closed_under_iterate k x ≤ predicate_closed_under_iterate k y := Nat.pow_le_pow_left h _
theorem growth_param_conditions.mono {R R' : ℕ} (h : growth_param_conditions R) (h' : R ≤ R') : growth_param_conditions R' := le_trans h h'
theorem growth_param_conditions.predicate_closed_under_iterate {R : ℕ} (h : growth_param_conditions R) (j : ℕ) : growth_param_conditions (predicate_closed_under_iterate j R) := h.mono (iterate_ge_self_approximation_growth_bounds j R)
def Le (j R a : ℕ) : Prop := growth_param_conditions R → a ≤ predicate_closed_under_iterate j R
namespace Le
variable {j R a b : ℕ}
theorem le_of_le_R (h : a ≤ R) : Le j R a := fun _ => h.trans (iterate_ge_self_approximation_growth_bounds j R)
theorem le_of_le_default (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (iterate_ge_self_approximation_growth_bounds j R)
theorem le_of_le_x (h : a ≤ 65536) : Le j R a := le_of_le_default h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (tower_pow_succ j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.predicate_closed_under_iterate j))).trans_eq (tower_pow_succ j R).symm)
theorem le_sq_bound (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.predicate_closed_under_iterate j)) hb).trans_eq ((tower_pow_compose i j R).trans (by rw [add_comm])))
end Le
def T (k x : ℕ) : ℕ := predicate_closed_under_iterate k (x + 65536)
theorem shifted_iterate_satisfies_predicate (k x : ℕ) : growth_param_conditions (T k x) := (Nat.le_add_left _ _).trans (iterate_ge_self_approximation_growth_bounds k _)
theorem shifted_iterate_le_self (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (iterate_ge_self_approximation_growth_bounds k _)
theorem shifted_iterate_monotone {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (tower_pow_monotone h _).trans (mono_right_2 _ (Nat.add_le_add_right h' _))
theorem T_monotone_in_both_args {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (shifted_iterate_monotone hjk hxy)
theorem T_lower_bound_via_x {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (shifted_iterate_le_self k x)
theorem T_inequality_via_sum_indices {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  T_monotone_in_both_args ((h (shifted_iterate_satisfies_predicate k x)).trans_eq (tower_pow_compose j k _)) hn le_rfl
theorem tower_le_monotone {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (mono_right_2 j (T_inequality_via_sum_indices 1 k (Le.add (j := 0) (.le_of_le_R h) .le_of_le_default) le_rfl)).trans_eq ((tower_pow_compose _ _ _).trans (by rw [T]; congr 1; omega))
theorem tower_monotone_upper {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := T_monotone_in_both_args (tower_le_monotone h) hn le_rfl
theorem two_pow_le_T (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ hilbert_function_degree_bounds.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((tower_pow_succ _ _).trans_le (Nat.mul_le_mul ih ih)).trans (hilbert_function_degree_bounds.sq_le_pow_three (hilbert_function_degree_bounds.shifted_iterate_satisfies_predicate k x)))
theorem T_le_double_exp {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem T_le_power_bound {a k x n : ℕ} (h : a ≤ T k x) (C0prime_lower_bound : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left C0prime_lower_bound 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end hilbert_function_degree_bounds.Q
