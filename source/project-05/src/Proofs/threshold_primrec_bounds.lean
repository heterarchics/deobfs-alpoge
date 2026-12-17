module
public import Proofs.pochhammer_factorization
public import Proofs.prime_factor_bound
public import Proofs.padic_valuation_log_bound
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

def threshold_function_valuation_height_bounds_5 (k : ℕ) : ℕ := max 100 (257 * k + 1)

private theorem two_k_le_two_pow_k_plus_two : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := two_k_le_two_pow_k_plus_two (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1] at ih
    rw [e2]
    linarith

private theorem log_two_le_linear_bound (b : ℕ) : 2 * Nat.log 2 b ≤ b + 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Nat.pow_log_le_self 2 hb
    have h2 := two_k_le_two_pow_k_plus_two (Nat.log 2 b)
    linarith

theorem threshold_function_monotone_valuation_height_bounds_5 : Monotone threshold_function_valuation_height_bounds_5 := by
  intro a b hab
  exact max_le_max le_rfl (by omega)

theorem threshold_function_primrec : Primrec threshold_function_valuation_height_bounds_5 := by
  unfold threshold_function_valuation_height_bounds_5
  exact Primrec.nat_max.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 257) Primrec.id) (Primrec.const 1))

theorem factorial_dividing_descfactorial_contradiction {K : ℕ → ℕ → ℕ → ℕ} (hK : eval_height_bound_valuation_height_bounds_5_3 K) (n m b : ℕ)
    (hn : threshold_function_valuation_height_bounds_5 (K 100 (Nat.factorial 100) 1) ≤ n) (hm : 100 ≤ m) (hmn : 2 * m < n)
    (nonvanishing_log_representation : (m : ℝ) ≤ 10 * Real.logb 2 n) (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b)
    (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 100 (Nat.factorial 100) 1
  have h_n_lower_bound : 100 ≤ n := le_trans (le_max_left _ _) hn
  have main_result_q_submodule_and_formal_series : 257 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h_257k_plus_one_le_n : (257 : ℝ) * k + 1 ≤ n := by exact_mod_cast main_result_q_submodule_and_formal_series
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmn' : m ≤ n := by omega
  have hD : n.descFactorial m ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have lam_ge_hundred : n.descFactorial 100 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hm)
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds (n.descFactorial 100) ≤ radical_diophantine_approximation_height_bounds (n.descFactorial m) := by
    unfold radical_diophantine_approximation_height_bounds
    apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono lam_ge_hundred hD)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4 := largest_prime_factor_bound hp
  have ideal_restriction_norm_bound := pochhammer_coefficient_inequality hK (j := 100) (by norm_num) n h_n_lower_bound
  have hA : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have not_lt_hyp : (radical_diophantine_approximation_height_bounds (n.descFactorial 100) : ℝ) ≤ (radical_diophantine_approximation_height_bounds (n.descFactorial m) : ℝ) := by
      exact_mod_cast delta_bound_hypothesis
    have h_a4_ne_zero : (radical_diophantine_approximation_height_bounds (n.descFactorial m) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at ideal_restriction_norm_bound h_a4_ne_zero
    calc (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (radical_diophantine_approximation_height_bounds (n.descFactorial 100) : ℝ) := ideal_restriction_norm_bound
      _ ≤ (k : ℝ) * (4 : ℝ) ^ b := mul_le_mul_of_nonneg_left (not_lt_hyp.trans h_a4_ne_zero) transition_matrix_existence
  have hv1 : padicValNat 2 b.factorial ≤ padicValNat 2 (n.descFactorial m) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← padicValNat_dvd_iff_le hD]
    exact pow_padicValNat_dvd.trans hdvd
  have global_presentation_existence_conjecture_trivial := padic_val_desc_factorial_bound hmn'
  have h_projection_2 := factorial_padic_log_bound b
  have hlb := log_two_le_linear_bound b
  have hb : b ≤ 2 * m + 2 * Nat.log 2 n + 4 := by omega
  have hln : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    simpa using this
  have h_ceil_bound_3 : (b : ℝ) ≤ Real.logb 2 n * 22 + 4 := by
    have : (b : ℝ) ≤ 2 * m + 2 * (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hb
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mem_k : (2 : ℝ) ^ (8 : ℝ) = 256 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h_tower_rewrite : (4 : ℝ) ^ b ≤ 256 * (n : ℝ) ^ (44 : ℝ) := by
    calc (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 * b : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n * 44 + 8) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
      _ = 256 * (n : ℝ) ^ (44 : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hnpos, mem_k]
          ring
  have hsplit : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) = (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have h_det_norm_lower_bound : (n : ℝ) ≤ (n : ℝ) ^ ((109 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have n_pow_pos : 0 < (n : ℝ) ^ (44 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hmid : (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) ≤ (n : ℝ) ^ (44 : ℝ) * (256 * k) := by
    have h1 := hA.trans (mul_le_mul_of_nonneg_left h_tower_rewrite transition_matrix_existence)
    rw [hsplit] at h1
    linarith
  have h_j_bound_5 := le_of_mul_le_mul_left hmid n_pow_pos
  linarith

end valuation_height_bounds_4
