module
public import Proofs.prime_log_sum_bound_2
public import Proofs.padic_valuation_log_bound
public import Proofs.conjugate_embedding_norm_bound
public import Proofs.vojta_log_inequality

@[expose] public section

open scoped NumberField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem prime_divisor_of_norm_existence (θ : 𝓞 K) {B : ℝ} (hθ : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (h_regulator_bound : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) {N : ℕ} (hB : 2 * B ≤ N)
    (hN : 1000 * finrank ℚ K * S₀ ^ 2 ≤ N) :
    ∃ n ∈ Finset.Ioc (N : ℤ) (2 * N), ∃ l, l.Prime ∧ l ∉ S ∧
      l ∣ (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
  classical
  set d := finrank ℚ K
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have h_n_ge_1000 : (1000 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
    nlinarith
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  by_contra hcon
  push Not at hcon
  set M : ℤ → ℕ := fun n => (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs with hM
  set I := Finset.Ioc (N : ℤ) (2 * N) with hI
  have abs_of_pos_m : ∀ n : ℤ, (M n : ℝ) = |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    intro n
    simp [hM, Nat.cast_natAbs, Int.cast_abs]
  have hpos : ∀ n ∈ I, 0 < (M n : ℝ) := by
    intro n hn
    rw [abs_of_pos_m]
    exact lt_of_lt_of_le (by positivity) (norm_lower_upper_bound θ hθ hB hn).1
  have ideal_restriction_norm_bound : ∀ n ∈ I, d * Real.log (N / 2) ≤ Real.log (M n) := by
    intro n hn
    rw [← Real.log_pow, abs_of_pos_m]
    exact Real.log_le_log (by positivity) (norm_lower_upper_bound θ hθ hB hn).1
  have bound_monotone_exponent : ∀ n ∈ I, Real.log |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| ≤ d * Real.log (3 * N) := by
    intro n hn
    rw [← Real.log_pow, ← abs_of_pos_m]
    exact Real.log_le_log (hpos n hn) (by rw [abs_of_pos_m]; exact (norm_lower_upper_bound θ hθ hB hn).2)
  have kernel_nonzero : ∀ n ∈ I, Algebra.norm ℤ ((n : 𝓞 K) - θ) ≠ 0 := by
    intro n hn h0
    have := hpos n hn
    simp [hM, h0] at this
  have hloc : ∀ n ∈ I, Real.log (M n) = ∑ l ∈ S, (padicValNat l (M n) : ℝ) * Real.log l := by
    intro n hn
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    refine Finset.sum_subset ?_ ?_ |>.trans (Finset.sum_congr rfl ?_)
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      by_contra hpS
      exact hcon n hn p hp.1 hpS hp.2.1
    · intro p _ hp
      rw [Finsupp.notMem_support_iff] at hp
      simp [hp]
    · intro p hp
      rw [Nat.factorization_def _ (hS p hp)]
  have hcard : (S.card : ℝ) ≤ 2 * S₀ := by
    have linear_le_tower : ∀ l ∈ S, Real.log 2 ≤ Real.log l := fun l hl =>
      Real.log_le_log (by norm_num) (by exact_mod_cast (hS l hl).two_le)
    have h1 : (S.card : ℝ) * Real.log 2 ≤ S₀ := by
      have := Finset.card_nsmul_le_sum S (fun l => Real.log (l : ℝ)) (Real.log 2) linear_le_tower
      rw [nsmul_eq_mul] at this
      linarith
    have := Real.log_two_gt_d9
    have h0 : (0 : ℝ) ≤ S.card := by positivity
    nlinarith
  have hI' : I = Finset.Ioc (N : ℤ) ((N : ℤ) + (N : ℕ)) := by rw [hI, two_mul]
  have hlocal : ∀ l ∈ S, (∑ n ∈ I, (padicValNat l (M n) : ℝ)) * Real.log l ≤
      d * N * Real.log l / ((l : ℝ) - 1) + d * (d * Real.log (3 * N)) := by
    intro l hl
    rw [hI'] at kernel_nonzero bound_monotone_exponent ⊢
    exact p_adic_valuation_sum_bound θ (hS l hl) (N : ℤ) N
      (by have : (0 : ℝ) ≤ Real.log (3 * N) := Real.log_nonneg (by linarith); positivity) kernel_nonzero bound_monotone_exponent
  have h_vanishes_2 : ∑ n ∈ I, Real.log (M n) ≤
      d * N * (Real.log S₀ + 6) + 2 * S₀ * d ^ 2 * Real.log (3 * N) := by
    rw [Finset.sum_congr rfl hloc, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    refine (Finset.sum_le_sum hlocal).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ l ∈ S, d * N * Real.log l / ((l : ℝ) - 1) =
        d * N * ∑ l ∈ S, Real.log l / ((l : ℝ) - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    have h2 := sum_primes_log_over_l_minus_one_bound hS h_regulator_bound hsum
    have hL : (0 : ℝ) ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
    have h3 : (S.card : ℝ) * (d * (d * Real.log (3 * N))) ≤ 2 * S₀ * d ^ 2 * Real.log (3 * N) := by
      have : 0 ≤ d * (d * Real.log (3 * N)) := by positivity
      nlinarith
    have h4 : (d : ℝ) * N * ∑ l ∈ S, Real.log l / ((l : ℝ) - 1) ≤ d * N * (Real.log S₀ + 6) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have h_card_bound_13 : I.card = N := by
    rw [hI, Int.card_Ioc]
    omega
  have h_psi_sub_deriv : d * N * Real.log (N / 2) ≤ ∑ n ∈ I, Real.log (M n) := by
    have := Finset.card_nsmul_le_sum I (fun n => Real.log (M n)) _ ideal_restriction_norm_bound
    rw [nsmul_eq_mul, h_card_bound_13] at this
    linarith
  have hlt := log_inequality_bound moller_column_decomposition h_regulator_bound hN
  linarith
