module
public import Proofs.pochhammer_factorization
public import Proofs.prime_factor_bound
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

def exponential_growth_function_valuation_height_bounds_5 (k : ℕ) : ℕ := 16 ^ (3 * 16 ^ 100 + 198 * k) * k ^ 2 + 1

theorem exponential_growth_function_monotone : Monotone exponential_growth_function_valuation_height_bounds_5 := by
  intro k l exists_compatible_beta
  unfold exponential_growth_function_valuation_height_bounds_5
  gcongr

private theorem iterate_mul_one_eq_pow_valuation_height_bounds_5 (a m : ℕ) : (fun x => a * x)^[m] 1 = a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem exponential_growth_function_primrec : Primrec exponential_growth_function_valuation_height_bounds_5 := by
  have exp_nilpotent_intertiner : Primrec fun k : ℕ => 3 * 16 ^ 100 + 198 * k :=
    Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 198) Primrec.id)
  have house_pow_le_pow_house : Primrec fun k : ℕ => 16 ^ (3 * 16 ^ 100 + 198 * k) :=
    (Primrec.nat_iterate exp_nilpotent_intertiner (Primrec.const 1)
      (Primrec.nat_mul.comp₂ (Primrec₂.const 16) Primrec₂.right)).of_eq fun k => iterate_mul_one_eq_pow_valuation_height_bounds_5 _ _
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp house_pow_le_pow_house (Primrec.nat_mul.comp Primrec.id Primrec.id))
    (Primrec.const 1)).of_eq fun k => by simp [exponential_growth_function_valuation_height_bounds_5, sq]

private theorem div_three_pow_le_factorial (b : ℕ) : (b / 3) ^ b ≤ b.factorial := by
  have h1 : (b : ℝ) ^ b / b.factorial ≤ Real.exp b := Real.pow_div_factorial_le_exp (b : ℝ) (by positivity) b
  have h2 : Real.exp (b : ℝ) ≤ 3 ^ b := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le b
  have h3 : (b : ℝ) ^ b ≤ 3 ^ b * b.factorial := by
    rw [div_le_iff₀ (by positivity)] at h1
    calc (b : ℝ) ^ b ≤ Real.exp b * b.factorial := h1
      _ ≤ 3 ^ b * b.factorial := by gcongr
  have h4 : (((b / 3 : ℕ) : ℝ) * 3) ≤ b := by exact_mod_cast Nat.div_mul_le_self b 3
  have h5 : ((b / 3 : ℕ) : ℝ) ^ b * 3 ^ b ≤ 3 ^ b * b.factorial := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h4 b).trans h3
  have reduction_coordinate_height_dichotomy : ((b / 3 : ℕ) : ℝ) ^ b ≤ b.factorial := by
    rw [mul_comm] at h5
    exact le_of_mul_le_mul_left h5 (by positivity)
  exact_mod_cast reduction_coordinate_height_dichotomy

theorem main_contradiction {K : ℕ → ℕ → ℕ → ℕ} (hK : eval_height_bound_valuation_height_bounds_5_3 K) (n m b : ℕ)
    (hn : exponential_growth_function_valuation_height_bounds_5 (K 2 2 1) ≤ n) (hm : 2 ≤ m) (h_m_lt_100 : m < 100) (hmn : 2 * m < n)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b) (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 2 2 1 with hk
  have h2n : 2 ≤ n := by lia
  have module_hom : n.descFactorial 2 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (n := n) hm)
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds (n.descFactorial 2) ≤ 4 ^ b :=
    largest_prime_factor_bound fun p hp' hpd => hp p hp' (hpd.trans module_hom)
  have hle : √(n : ℝ) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have h1 := pochhammer_coefficient_inequality hK (j := 2) (by norm_num) n h2n
    have e : ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow, Nat.factorial_two] at h1
    exact h1.trans (by gcongr; exact_mod_cast delta_bound_hypothesis)
  have hsq : n ≤ k ^ 2 * 16 ^ b := by
    have h1 := pow_le_pow_left₀ (by positivity) hle 2
    rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm b 2, pow_mul] at h1
    norm_num at h1
    exact_mod_cast h1
  have hfac : b.factorial ≤ n ^ 99 := by
    have hpos : 0 < n.descFactorial m := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]; lia
    exact (Nat.le_of_dvd hpos hdvd).trans ((Nat.descFactorial_le_pow n m).trans
      (Nat.pow_le_pow_right (by lia) (by lia)))
  by_cases hb : b < 3 * 16 ^ 100 + 198 * k
  · have h1 : k ^ 2 * 16 ^ b ≤ k ^ 2 * 16 ^ (3 * 16 ^ 100 + 198 * k) := by
      gcongr
    have h2 : exponential_growth_function_valuation_height_bounds_5 k = 16 ^ (3 * 16 ^ 100 + 198 * k) * k ^ 2 + 1 := by unfold exponential_growth_function_valuation_height_bounds_5; rfl
    generalize 16 ^ (3 * 16 ^ 100 + 198 * k) = T at h1 h2
    rw [h2, mul_comm] at hn
    exact absurd (hsq.trans h1) (by lia)
  · replace hb := not_lt.mp hb
    have h3 : 16 ^ 100 ≤ b / 3 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; lia
    have transfer_prop_a : k ^ 198 < 16 ^ b := by
      calc k ^ 198 < (2 ^ k) ^ 198 := Nat.pow_lt_pow_left k.lt_two_pow_self (by norm_num)
        _ = 2 ^ (198 * k) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by lia)
        _ ≤ 16 ^ b := Nat.pow_le_pow_left (by norm_num) b
    have ideal_restriction_norm_bound : k ^ 198 * 16 ^ (99 * b) < b.factorial := by
      calc k ^ 198 * 16 ^ (99 * b) < 16 ^ b * 16 ^ (99 * b) :=
            Nat.mul_lt_mul_of_pos_right transfer_prop_a (by positivity)
        _ = (16 ^ 100) ^ b := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (b / 3) ^ b := Nat.pow_le_pow_left h3 b
        _ ≤ b.factorial := div_three_pow_le_factorial b
    have bound_monotone_exponent : n ^ 99 ≤ k ^ 198 * 16 ^ (99 * b) := by
      calc n ^ 99 ≤ (k ^ 2 * 16 ^ b) ^ 99 := Nat.pow_le_pow_left hsq 99
        _ = k ^ 198 * 16 ^ (99 * b) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    lia

end valuation_height_bounds_4
