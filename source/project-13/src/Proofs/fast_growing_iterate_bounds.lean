import Proofs.fast_growing_dominance

section

namespace bounded_height_framework.V.algebraic_independence_bounding
variable {G G' : ℕ → ℕ}

namespace good_function_structure_probabilistic_independence_bounds

theorem g_lower_bound_linear (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lower_tail_sup (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by have := h.g_lower_bound_linear b; omega

theorem sum_le_iterate_G_succ (h : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lower_tail_sup (G^[i] b); omega

theorem iterate_grow_increasing (h : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b :=
  le_trans (Nat.le_add_right _ _) (h.sum_le_iterate_G_succ i b)

theorem iterate_bound_lifted_polynomial_bounds (h : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.iterate_grow_increasing k b'))

theorem up (h : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (h.iterate_bound_lifted_polynomial_bounds hij le_rfl)

theorem iterate_grow_power_bound (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem two_pow_q_le_C (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤
    G^[i + 1] b :=
  h.iterate_grow_power_bound (by omega) (by omega)

theorem c_plus_8_le_C (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith) (h.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorial_le_next_iterate_fast_growing_iterate_bounds (h : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.two_pow_q_le_C hx hx)

theorem iterate_two_lower_bound_1000 (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num)
      (h.iterate_grow_power_bound (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.iterate_grow_power_bound (i := 1) (b := b) (x := 6) (y := 6) (by omega)
      (by omega))

theorem iterate (h : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : 0 < i) : good_function_structure_probabilistic_independence_bounds G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.iterate_bound_lifted_polynomial_bounds (i := 1) hi le_rfl)⟩

theorem iterate_bounded_by_ackermann_like (h : good_function_structure_probabilistic_independence_bounds G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ iterated_99_composition G b :=
  h.iterate_bound_lifted_polynomial_bounds hn le_rfl

theorem pow_99_iterate_bounded_by_f_omega (h : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ iterated_99_composition G b :=
  h.iterate_bounded_by_ackermann_like (h.up (h.two_pow_q_le_C (le_trans (by norm_num) (h.iterate_two_lower_bound_1000 b))
    (le_trans (by omega) (h.iterate_two_lower_bound_1000 b))) (by norm_num))

theorem G_le_f_omega (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ iterated_99_composition G b := h.pow_99_iterate_bounded_by_f_omega (i := 0) (by norm_num) b

theorem iterated_99_composition (h : good_function_structure_probabilistic_independence_bounds G) : good_function_structure_probabilistic_independence_bounds (iterated_99_composition G) :=
  ⟨fun _ _ hb => h.iterate_bound_lifted_polynomial_bounds (h.iterate_bound_lifted_polynomial_bounds le_rfl hb) hb, fun b => (h.2 b).trans (h.G_le_f_omega b)⟩

theorem iterate_f_omega_is_fast_growing (h : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) : good_function_structure_probabilistic_independence_bounds (algebraic_independence_bounding.iterated_99_composition^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.iterated_99_composition

theorem iterate_f_omega_monotone (h : good_function_structure_probabilistic_independence_bounds G) (i j b : ℕ) : algebraic_independence_bounding.iterated_99_composition^[i] G b ≤ algebraic_independence_bounding.iterated_99_composition^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.iterate_f_omega_is_fast_growing _).G_le_f_omega b)

theorem power_bound_U_sixty (h : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_bound_lifted_polynomial_bounds (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end good_function_structure_probabilistic_independence_bounds

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem level_relation.lift {i : ℕ} (h : level_relation (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b).trans
    ((h.1.iterate_f_omega_monotone 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end bounded_height_framework.V.algebraic_independence_bounding
