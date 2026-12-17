import Proofs.seminorm_closure_implications

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.iterated_exp_monotonicity

private theorem ex_lower_bound_linear (s : ℕ) : s + 2 ≤ ex s := by
  unfold ex
  exact Nat.le_self_pow (by omega) _

private theorem tower_exponent_is_monotone : Monotone ex := by
  intro s s' h
  unfold ex
  calc (s + 2) ^ (s + 2) ≤ (s' + 2) ^ (s + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (s' + 2) ^ (s' + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_monotone_teichmuller_lift_construction_3 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := ex_lower_bound_linear (ex^[n] s); omega)

theorem iterate_monotone_in_argument (n : ℕ) {s s' : ℕ} (h : s ≤ s') : ex^[n] s ≤ ex^[n] s' :=
  tower_exponent_is_monotone.iterate n h

theorem pow_le_iterated_exp_succ {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a ^ b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  calc a ^ b ≤ (ex^[n] s + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (ex^[n] s + 2) ^ (ex^[n] s + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem product_iterate_bound {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a * b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  set x := ex^[n] s
  calc a * b ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem small_le_iterated_exp_five (g : ℕ) : small g ≤ ex^[5] g := by
  have h1 : 4 * g + 2 ≤ ex^[1] g := by
    show 4 * g + 2 ≤ ex g
    unfold ex
    calc 4 * g + 2 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := product_iterate_bound h1 h1
  have h3 := product_iterate_bound h2 h2
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = (4 * g + 2) * (4 * g + 2) * ((4 * g + 2) * (4 * g + 2)) := by ring
      _ ≤ _ := h3
  have h5 := pow_le_iterated_exp_succ h4 h4
  unfold small
  exact (Nat.factorial_le_pow _).trans (h5.trans (iterate_monotone_teichmuller_lift_construction_3 (by omega) g))

theorem poly_le_iterated_exp_three {g : ℕ} (hg : 0 < g) : 10000 * g ^ 4 ≤ ex^[3] g := by
  have h1 : 10 * g ≤ ex^[1] g := by
    show 10 * g ≤ ex g
    unfold ex
    calc 10 * g ≤ (g + 2) ^ 3 := by
          have e : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
          omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := product_iterate_bound h1 h1
  have h3 := product_iterate_bound h2 h2
  calc 10000 * g ^ 4 = 10 * g * (10 * g) * (10 * g * (10 * g)) := by ring
    _ ≤ _ := h3

theorem iterated_exponential_bounded_by_tower {g n : ℕ} (hg : 0 < g) (hn : n ≤ 10000 * g ^ 4) : ex^[n] g ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  unfold tower_exponential_bound_integral_covering_and_lifting
  exact iterate_monotone_teichmuller_lift_construction_3 (hn.trans ((poly_le_iterated_exp_three hg).trans (iterate_monotone_teichmuller_lift_construction_3 (by omega) g))) g

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.iterated_exp_monotonicity
