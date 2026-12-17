module
public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Finset
open scoped Nat

private theorem sum_neg_13_12_power_bounded (K : ℕ) :
    ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(13 : ℝ) / 12)) (Set.Icc 1 (1 + K)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have h := hanti.sum_le_integral
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => ?_⟩)] at h
  · have hpos : 0 ≤ ((1 : ℝ) + K) ^ (-(13 : ℝ) / 12 + 1) := by positivity
    calc ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12)
        = ∑ i ∈ range K, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(13 : ℝ) / 12) := by
          refine sum_congr rfl fun i _ => ?_
          push_cast
          ring_nf
      _ ≤ _ := h
      _ ≤ 12 := by
          rw [Real.one_rpow, div_le_iff_of_neg (by norm_num)]
          linarith
  · rcases Set.mem_uIcc.1 h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private theorem sum_primes_neg_13_12_power_bounded (S : Finset ℕ) :
    ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  calc ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12)
      ≤ ∑ p ∈ Ico 2 (S.sup id + 2), (p : ℝ) ^ (-(13 : ℝ) / 12) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨hpS, p_ge_five⟩ := mem_filter.1 hp
        have hle : p ≤ S.sup id := le_sup (f := id) hpS
        rw [mem_Ico]
        omega
    _ = ∑ i ∈ range (S.sup id), ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact sum_congr rfl fun i _ => by rw [add_comm]
    _ ≤ 12 := sum_neg_13_12_power_bounded _

private noncomputable def multiplicative_function_norm (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  |counting_function_weierstrass_curve_modular_arithmetic f n| * (n : ℝ) ^ ((1 : ℝ) / 36)

private theorem multiplicative_function_norm_at_one (hmul : multiplicative_function_properties) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : stable_mod_p_for_p_2_3 f) : multiplicative_function_norm f 1 = 1 := by
  simp [multiplicative_function_norm, (hmul f hf).2.1]

private theorem multiplicative_function_norm_multiplicative (hmul : multiplicative_function_properties) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : stable_mod_p_for_p_2_3 f) {m n : ℕ} (hmn : m.Coprime n) :
    multiplicative_function_norm f (m * n) = multiplicative_function_norm f m * multiplicative_function_norm f n := by
  simp only [multiplicative_function_norm, (hmul f hf).2.2 m n hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

private theorem multiplicative_function_norm_factorization (hmul : multiplicative_function_properties) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : stable_mod_p_for_p_2_3 f) {n : ℕ} (hn : n ≠ 0) :
    multiplicative_function_norm f n = n.factorization.prod fun p e => multiplicative_function_norm f (p ^ e) :=
  Nat.multiplicative_factorization _ (fun _ _ h => multiplicative_function_norm_multiplicative hmul hf h)
    (multiplicative_function_norm_at_one hmul hf) hn

private theorem prime_power_sum_bound_weierstrass_curve_modular_arithmetic (h_cong_lift : prop_large_prime_sum_bound) (h_small_prime_bound : prop_small_prime_sum_bound)
    (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ range E, multiplicative_function_norm f (p ^ e) ≤
      (if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
        Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) := by
  simp only [multiplicative_function_norm, Nat.cast_pow]
  rcases eq_or_ne p 2 with rfl | h2
  · simpa using (h_small_prime_bound f 2 (Or.inl rfl)).2.2 E
  rcases eq_or_ne p 3 with rfl | h3
  · simpa using (h_small_prime_bound f 3 (Or.inr rfl)).2.2 E
  have h5 : 5 ≤ p := by
    by_contra h
    interval_cases p <;> first | omega | norm_num at hp
  simp only [h2, h3, h5, ite_false, ite_true, one_mul]
  refine ((h_cong_lift f p hp h5).2 E).trans ?_
  linarith [Real.add_one_le_exp (20 * (p : ℝ) ^ (-(13 : ℝ) / 12))]

theorem main_result_partial_sum_bound : prop_implication_d_weierstrass_curve_modular_arithmetic := by
  intro hmul log_height_division_bound h_cong_lift h_small_prime_bound f hf N
  have hN : N ! ≠ 0 := Nat.factorial_ne_zero N
  have hsub : Icc 1 N ⊆ (N !).divisors := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    exact Nat.mem_divisors.2 ⟨Nat.dvd_factorial h1 h2, hN⟩
  have exp_nilpotent_intertiner : Real.exp 240 ≤ 3 ^ 240 := by
    rw [show (240 : ℝ) = (240 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 240
  have f_e_times_bound : ∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1) ≤ 2 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have prime_factor_prod_bound : ∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1) ≤ 3 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have hsum : ∑ p ∈ (N !).primeFactors, (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) ≤ 12 :=
    (sum_filter _ _).symm.le.trans (sum_primes_neg_13_12_power_bounded _)
  calc ∑ n ∈ Icc 1 N, |counting_function_weierstrass_curve_modular_arithmetic f n| * (n : ℝ) ^ ((1 : ℝ) / 36)
      ≤ ∑ n ∈ (N !).divisors, multiplicative_function_norm f n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ p ∈ (N !).primeFactors,
          ∑ e ∈ range ((N !).factorization p + 1), multiplicative_function_norm f (p ^ e) := by
        rw [← log_height_division_bound ℝ (fun p e => multiplicative_function_norm f (p ^ e))
          (fun _ => by simpa using multiplicative_function_norm_at_one hmul hf) _ hN]
        exact sum_congr rfl fun n hn =>
          multiplicative_function_norm_factorization hmul hf (Nat.pos_of_mem_divisors hn).ne'
    _ ≤ ∏ p ∈ (N !).primeFactors, ((if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
          Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by unfold multiplicative_function_norm; positivity)
          fun _ hp => prime_power_sum_bound_weierstrass_curve_modular_arithmetic h_cong_lift h_small_prime_bound f (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1)) *
          (∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1)) *
          Real.exp (20 * ∑ p ∈ (N !).primeFactors,
            (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) := by
        rw [prod_mul_distrib, prod_mul_distrib, mul_sum, Real.exp_sum]
    _ ≤ 2 ^ 17 * 3 ^ 17 * Real.exp (20 * 12) := by
        gcongr
    _ ≤ constant_six_seventeen_three_twentyforty := by
        rw [constant_six_seventeen_three_twentyforty, show (20 : ℝ) * 12 = 240 by norm_num]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (6 : ℝ) ^ 17 = 2 ^ 17 * 3 ^ 17 by norm_num]
        gcongr

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
