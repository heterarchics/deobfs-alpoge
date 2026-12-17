import Proofs.iterated_ackermann_bounds
set_option autoImplicit false

namespace transcendence_main_conjectures.ackermann_height_bounds.W
open transcendence_main_conjectures.W

theorem multidegree_induction {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (bounded_integral_matrix : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ iterated_ack 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : bounded_by_m 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : bounded_by_m 7 (100 ^ 8) (n + M n) (M n) := bounded_by_m.le_of_le_R (Nat.le_add_left _ _)
  have h3 : bounded_by_m 7 (100 ^ 8 + 1) (n + M n) n := bounded_by_m.le_of_le_R (Nat.le_add_right _ _)
  have h4 : bounded_by_m 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) := bounded_by_m.step_succ (bounded_by_m.add h3 (bounded_by_m.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [bounded_integral_matrix]; ring
    _ ≤ iterated_ack 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ iterated_ack 7 (100 ^ 8 + 3) (n + M n) := iterated_ack_monotone le_rfl (by norm_num) le_rfl

theorem numeric_bound_100_pow_8_plus_12 : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (sigma_tendsto_at_top (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (sigma_tendsto_at_top (k := 7) (by norm_num)).1

theorem inv_2 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (bounded_integral_matrix : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, iterated_ack 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := multidegree_induction fb bounded_integral_matrix 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc iterated_ack 7 8 (0 + 1 + M (0 + 1)) ≤ iterated_ack 7 8 (iterated_ack 7 (100 ^ 8 + 3) (0 + 1)) := iterated_ack_monotone le_rfl le_rfl s
      _ = iterated_ack 7 (8 + (100 ^ 8 + 3)) (0 + 1) := iterated_ack_add
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := iterated_ack_bound
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [numeric_bound_100_pow_8_plus_12])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := multidegree_induction fb bounded_integral_matrix (n + 1)
    have t : bounded_by_m 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := bounded_by_m.pow (bounded_by_m.le_of_le_default (j := 0)) (bounded_by_m.le_of_le_default (j := 0))
    have u : bounded_by_m 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      bounded_by_m.add (bounded_by_m.add t (bounded_by_m.le_of_le_R le_rfl)) (bounded_by_m.le_of_le_default (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ iterated_ack 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ iterated_ack 7 8 (n + 1 + M (n + 1)) := bounded_by_m.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc iterated_ack 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ iterated_ack 7 8 (iterated_ack 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) := iterated_ack_monotone le_rfl le_rfl s
      _ = iterated_ack 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := iterated_ack_add
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := iterated_ack_bound
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem build_step_result {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (bounded_integral_matrix : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : bounded_by_m 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := bounded_by_m.mono (bounded_by_m.step_succ (j := 0) (bounded_by_m.le_of_le_R (Nat.le_add_right _ _))) (by norm_num)
  have b : bounded_by_m 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := bounded_by_m.step_succ (j := 0) (bounded_by_m.le_of_le_R (Nat.le_add_left _ _))
  have h : bounded_by_m 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) := bounded_by_m.mul a (bounded_by_m.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ iterated_ack 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ iterated_ack 7 8 (n + 1 + M (n + 1)) := iterated_ack_monotone le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := inv_2 fb M0 bounded_integral_matrix n
end transcendence_main_conjectures.ackermann_height_bounds.W
