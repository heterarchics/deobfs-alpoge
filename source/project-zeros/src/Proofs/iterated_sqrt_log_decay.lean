module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
namespace filtration_data_field_galois_approximation

theorem linear_inequality_rearrangement_sieve_error_approximation {B d d' log_sqrt_q negation_vector_le term_ijsguf ex : ℝ} (hB : B ≤ d * (log_sqrt_q + negation_vector_le) + ex) (hQ : 2 * log_sqrt_q ≤ term_ijsguf)
    (hd' : 0 ≤ d') : B + log_sqrt_q * (2 * d' - d) ≤ d' * term_ijsguf + d * negation_vector_le + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def iterated_sqrt_mul (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem iterated_sqrt_mul_zero (b q : ℕ) : iterated_sqrt_mul b q 0 = q := rfl

theorem iterated_sqrt_mul_succ (b q j : ℕ) : iterated_sqrt_mul b q (j + 1) = Nat.sqrt (iterated_sqrt_mul b q j) * b := by
  unfold iterated_sqrt_mul
  rw [Function.iterate_succ_apply']

theorem iterated_sqrt_mul_positive {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ iterated_sqrt_mul b q j := by
  induction j with
  | zero => simpa [iterated_sqrt_mul_zero] using hq
  | succ j ih =>
    rw [iterated_sqrt_mul_succ]
    have : 1 ≤ Nat.sqrt (iterated_sqrt_mul b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem log_sqrt_bound_sieve_error_approximation (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem log_iterated_sqrt_halving {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (iterated_sqrt_mul b q (j + 1)) - 2 * Real.log b ≤ (Real.log (iterated_sqrt_mul b q j) - 2 * Real.log b) / 2 := by
  rw [iterated_sqrt_mul_succ]
  have hx1 : 1 ≤ iterated_sqrt_mul b q j := iterated_sqrt_mul_positive hb hq j
  have hs1 : 1 ≤ Nat.sqrt (iterated_sqrt_mul b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (iterated_sqrt_mul b q j) := by exact_mod_cast hs1
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := log_sqrt_bound_sieve_error_approximation (iterated_sqrt_mul b q j)
  push_cast
  rw [Real.log_mul hs0.ne' corollary_Q.ne']
  linarith

theorem log_iterated_sqrt_decay {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (iterated_sqrt_mul b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [iterated_sqrt_mul_zero]
  | succ j ih =>
    calc Real.log (iterated_sqrt_mul b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (iterated_sqrt_mul b q j) - 2 * Real.log b) / 2 := log_iterated_sqrt_halving hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem iterated_sqrt_mul_bounded_by_b_pow_four {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : iterated_sqrt_mul b q N < b ^ 4 := by
  have hle := log_iterated_sqrt_decay hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (iterated_sqrt_mul b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have h_vanishing_lift : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (iterated_sqrt_mul b q N) :=
    Real.log_le_log h_vanishing_lift (by exact_mod_cast hc)
  linarith

theorem first_crossing_below_bound {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, iterated_sqrt_mul b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ iterated_sqrt_mul b q j := by
  classical
  have hex : ∃ i, iterated_sqrt_mul b q i < b ^ 4 := ⟨N, iterated_sqrt_mul_bounded_by_b_pow_four hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (iterated_sqrt_mul_bounded_by_b_pow_four hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem step_up_from_b4_to_b3 {b q j : ℕ} (h : b ^ 4 ≤ iterated_sqrt_mul b q j) : b ^ 3 ≤ iterated_sqrt_mul b q (j + 1) := by
  rw [iterated_sqrt_mul_succ]
  have : b ^ 2 ≤ Nat.sqrt (iterated_sqrt_mul b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (iterated_sqrt_mul b q   j) * b := Nat.mul_le_mul_right b this

end filtration_data_field_galois_approximation
end additive_combinatorics_sieve
