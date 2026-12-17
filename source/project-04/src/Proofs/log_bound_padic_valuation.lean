module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds Real

theorem log_N_bound_via_padic_valuation {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (radical_diophantine_approximation_height_bounds N) + (d : ℝ) ^ 2 * log d := by
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds N ≠ 0 := by
    unfold radical_diophantine_approximation_height_bounds
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : radical_diophantine_approximation_height_bounds N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ delta_bound_hypothesis) (pow_ne_zero _ hfac)
  have hdvd : N ∣ radical_diophantine_approximation_height_bounds N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases h_mem_cast : l ∣ N
    · have l_dvd_radical : l ∣ radical_diophantine_approximation_height_bounds N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, h_mem_cast, hN⟩)
      have h1 : 1 ≤ (radical_diophantine_approximation_height_bounds N).factorization l :=
        (hl.dvd_iff_one_le_factorization delta_bound_hypothesis).mp l_dvd_radical
      rw [Nat.factorization_mul (pow_ne_zero _ delta_bound_hypothesis) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (radical_diophantine_approximation_height_bounds N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd h_mem_cast]
      exact Nat.zero_le _
  have hle : N ≤ radical_diophantine_approximation_height_bounds N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have radical_height_pos : (0 : ℝ) < radical_diophantine_approximation_height_bounds N := by exact_mod_cast Nat.pos_of_ne_zero delta_bound_hypothesis
  have h_finrank_nonneg : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h_module_eq : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log h_finrank_nonneg
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((radical_diophantine_approximation_height_bounds N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log h_pos_n
        exact_mod_cast hle
    _ = d * log (radical_diophantine_approximation_height_bounds N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (radical_diophantine_approximation_height_bounds N) + d * (d * log d) := by gcongr
    _ = d * log (radical_diophantine_approximation_height_bounds N) + (d : ℝ) ^ 2 * log d := by ring

end valuation_height_bounds_4.entropy_structure
