import Proofs.empty_module_15
import Proofs.monotone_iterate_bounds
import Proofs.sc_iterate_growth
set_option autoImplicit false
namespace effective_complexity_bounds

def A (j : ℕ) : ℕ → ℕ := bounded_ackermann_dependence_framework.A (j + 5)
def U (c x : ℕ) : ℕ := (bounded_ackermann_dependence_framework.A 3)^[c] x
theorem recursive_step_A_succ (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := bounded_ackermann_dependence_framework.recursive_step_A_succ (j + 5) x
theorem A_monotone_effective_complexity_bounds (j : ℕ) : Monotone (A j) := bounded_ackermann_dependence_framework.A_monotone_effective_complexity_bounds _
theorem A_increasing (j x : ℕ) : x ≤ A j x := bounded_ackermann_dependence_framework.A_increasing _ x
theorem A_iterate_monotone_effective_complexity_bounds (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := bounded_ackermann_dependence_framework.A_iterate_monotone_effective_complexity_bounds _ h h'
theorem A_iterate_increasing (j a x : ℕ) : x ≤ (A j)^[a] x := bounded_ackermann_dependence_framework.A_iterate_increasing _ a x
theorem A_iterate_bound (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := bounded_ackermann_dependence_framework.A_iterate_bound (j + 5) h h'
theorem A_shifted_monotone {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : bounded_ackermann_dependence_framework.A j x ≤ A j' x' := bounded_ackermann_dependence_framework.A_monotone_two_args h h'
theorem A_monotone_two_args {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := bounded_ackermann_dependence_framework.A_monotone_two_args (by omega) h'
theorem T_bound_by_A_effective_complexity_bounds {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : hilbert_function_degree_bounds.T k x ≤ A j y := bounded_ackermann_dependence_framework.T_bound_by_A_effective_complexity_bounds _ h h'
theorem iterate_A_monotone {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := bounded_ackermann_dependence_framework.iterate_A_monotone (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := bounded_ackermann_dependence_framework.up h (by omega)
theorem localization_at_prime_derivation_existence_localization {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (A_iterate_bound j (by omega) le_rfl)
theorem triple_A_bound {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (A_iterate_bound j (by omega) le_rfl)
theorem A_lower_bound_shift (j x : ℕ) : x + 65536 ≤ A j x := bounded_ackermann_dependence_framework.A_lower_bound_shift _ x
theorem bounded_le_A {a x : ℕ} (j k : ℕ) (h : hilbert_function_degree_bounds.Le k (hilbert_function_degree_bounds.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := bounded_ackermann_dependence_framework.bounded_le_A _ k h hk
theorem U_zero_identity (x : ℕ) : U 0 x = x := rfl
theorem U_monotone {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := bounded_ackermann_dependence_framework.A_iterate_monotone_effective_complexity_bounds 3 h h'
theorem U_lower_bound (c x : ℕ) : x ≤ U c x := bounded_ackermann_dependence_framework.A_iterate_increasing 3 c x
theorem U_iterate_add (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem lie_ideal_dimension_bounds {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (U_monotone le_rfl h).trans ((U_iterate_add a b x).trans_le (U_monotone e le_rfl))
theorem A_small_le_U_succ {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : bounded_ackermann_dependence_framework.A j y ≤ U (c + 1) x := bounded_ackermann_dependence_framework.up h e
theorem T_small_le_U_succ {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : hilbert_function_degree_bounds.T k y ≤ U (c + 1) x := (bounded_ackermann_dependence_framework.T_bound_by_A_effective_complexity_bounds 3 e le_rfl).trans (A_small_le_U_succ h)
theorem bounded_le_U_succ {a x : ℕ} (c k : ℕ) (h : hilbert_function_degree_bounds.Le k (hilbert_function_degree_bounds.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (bounded_ackermann_dependence_framework.bounded_le_A 3 k h hk).trans (A_small_le_U_succ le_rfl)
theorem U_succ_lower_bound (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (bounded_ackermann_dependence_framework.A_lower_bound_shift 3 x).trans (A_small_le_U_succ (U_lower_bound c x))
theorem iterate_U_le_A4 {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ bounded_ackermann_dependence_framework.A 4 y :=
  (congrFun (Function.iterate_mul (bounded_ackermann_dependence_framework.A 3) c n) x).ge.trans (bounded_ackermann_dependence_framework.A_iterate_bound 3 (by omega) h')
theorem U_small_le_iterate_A4 {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (bounded_ackermann_dependence_framework.A 4)^[2] x :=
  have := bounded_ackermann_dependence_framework.A_lower_bound_shift 4 x
  bounded_ackermann_dependence_framework.A_iterate_bound 3 (by omega) (bounded_ackermann_dependence_framework.A_increasing 4 x)
theorem iterate_A4_le_A {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (bounded_ackermann_dependence_framework.A 4)^[n] x ≤ A j y :=
  (bounded_ackermann_dependence_framework.A_iterate_bound 4 (by omega) h').trans (bounded_ackermann_dependence_framework.A_monotone_two_args (by omega) le_rfl)
theorem ack_bound_by_fundamental_sequence {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (U_small_le_iterate_A4 h).trans (iterate_A4_le_A j (by omega) h')
theorem ack_succ_eq_iterate (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem ack_shift_le_fundamental (j x : ℕ) : ack (j + 3) x ≤ bounded_ackermann_dependence_framework.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (bounded_ackermann_dependence_framework.T_bound_by_A_effective_complexity_bounds (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, ack_succ_eq_iterate, bounded_ackermann_dependence_framework.recursive_step_A_succ]
    have := bounded_ackermann_dependence_framework.A_lower_bound_shift j x
    exact ((bounded_ackermann_dependence_framework.A_monotone_effective_complexity_bounds j).le_iterate_of_le ih _ 1).trans ((bounded_ackermann_dependence_framework.A_iterate_monotone_effective_complexity_bounds j le_rfl (by omega : 1 ≤ bounded_ackermann_dependence_framework.A j x)).trans
      (bounded_ackermann_dependence_framework.A_iterate_monotone_effective_complexity_bounds j (a := x + 1 + 1) (by omega) le_rfl))
theorem A_le_U_shift {k c x y : ℕ} (h : y ≤ U c x) : fast_growing_bounds_algebraic.A k y ≤ U (k + c) x :=
  ((bounded_ackermann_dependence_framework.A_monotone_effective_complexity_bounds 3).le_iterate_of_le (ack_shift_le_fundamental 3) k y).trans (lie_ideal_dimension_bounds h le_rfl)
theorem A_is_normal (j : ℕ) : fast_growing_bounds_algebraic.fast_growing_structure (A j) := ⟨A_monotone_effective_complexity_bounds j, fun R => (A_le_U_shift (c := 0) le_rfl).trans (ack_bound_by_fundamental_sequence j)⟩
attribute [irreducible] A U
end effective_complexity_bounds
