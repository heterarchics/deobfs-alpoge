import Proofs.seminorm_closure_implications

open Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.exponential_growth_bounds

private theorem square_le_ex_succ_hahn_series_coefficients_and_embeddings (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem ex_bound_n_le_ex_n (x : ℕ) : x ≤ ex x :=
  le_trans (by nlinarith) (square_le_ex_succ_hahn_series_coefficients_and_embeddings x)

private theorem le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (n x : ℕ) : x ≤ ex^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ex_bound_n_le_ex_n x).trans (ih _)

private theorem quadratic_le_six_iterated_exp (s : ℕ) : s ^ 2 + 8 * s + 7 ≤ ex^[6] s := by
  have h2 : ex (ex s) ≤ ex^[6] s := by
    rw [show 6 = 4 + 2 from rfl, Function.iterate_add_apply]
    exact le_iterated_ex_hahn_series_coefficients_and_embeddings_3 4 _
  have h1 := square_le_ex_succ_hahn_series_coefficients_and_embeddings s
  have h3 := square_le_ex_succ_hahn_series_coefficients_and_embeddings (ex s)
  nlinarith

private theorem factorial_growth_inequality (s a : ℕ) (ha : a ≤ s) :
    32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s ≤ 2 ^ (s ^ 2 + 6 * s + 5) := by
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ 2 ^ (2 * s) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (ha.trans hs.le) 2
  calc 32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s
      ≤ 2 ^ 5 * 2 ^ (2 * s) * 2 ^ (2 * s) * 2 ^ (s * (s + 1)) * 2 ^ s := by
        have h4 : ((2 : ℕ) ^ s) ^ 2 = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm]
        rw [h4]
        gcongr
        norm_num
    _ = 2 ^ (s ^ 2 + 6 * s + 5) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring

private theorem sum_power_bound_nat (s a p : ℕ) (ha : a ≤ s) :
    ∑ q ∈ range (p + 1), 2 ^ (s * (q + 1)) * 2 ^ (q + s) *
      (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q) ≤ 2 ^ (ex^[6] s * (p + 1)) := by
  set D := s ^ 2 + 6 * s + 5
  set c := s ^ 2 + 8 * s + 6
  have log_height_bound : ∀ q ∈ range (p + 1), 2 ^ (s * (q + 1)) * 2 ^ (q + s) *
      (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q) ≤ 2 ^ (c * (p + 1)) := by
    intro q hq
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    calc 2 ^ (s * (q + 1)) * 2 ^ (q + s) * (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q)
        ≤ 2 ^ (s * (q + 1)) * 2 ^ (q + s) * (2 ^ D) ^ (p - q) := by
          gcongr
          exact factorial_growth_inequality s a ha
      _ = 2 ^ (s * (q + 1) + (q + s) + D * (p - q)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (c * (p + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 : s * (q + 1) ≤ s * (p + 1) := Nat.mul_le_mul_left _ (by omega)
          have h2 : D * (p - q) ≤ D * p := Nat.mul_le_mul_left _ (by omega)
          have h3 : c * (p + 1) = s * (p + 1) + (p + s) + D * p + (s ^ 2 + s * p + 6 * s + 6) := by
            simp only [c, D]; ring
          rw [h3]
          exact (Nat.add_le_add (Nat.add_le_add h1 (by omega)) h2).trans (Nat.le_add_right _ _)
  calc ∑ q ∈ range (p + 1), 2 ^ (s * (q + 1)) * 2 ^ (q + s) *
        (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q)
      ≤ ∑ _q ∈ range (p + 1), 2 ^ (c * (p + 1)) := sum_le_sum log_height_bound
    _ = (p + 1) * 2 ^ (c * (p + 1)) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 2 ^ (p + 1) * 2 ^ (c * (p + 1)) := by
        gcongr
        exact (Nat.lt_two_pow_self).le
    _ = 2 ^ ((c + 1) * (p + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (ex^[6] s * (p + 1)) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ?_)
        exact quadratic_le_six_iterated_exp s

theorem sum_power_bound_real (s a p : ℕ) (ha : a ≤ s) :
    ∑ q ∈ range (p + 1), (2 : ℝ) ^ (s * (q + 1)) * 2 ^ (q + s) *
      (32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q) ≤ 2 ^ (ex^[6] s * (p + 1)) := by
  exact_mod_cast sum_power_bound_nat s a p ha

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.exponential_growth_bounds
