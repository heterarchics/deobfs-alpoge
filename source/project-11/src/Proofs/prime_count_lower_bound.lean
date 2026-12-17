import Proofs.growth_witness_sieve
import Proofs.central_binom_prime_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

def prime_count_lower_bound_multivariate_polynomial_homogeneous : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (prime_count_in_range J : ℝ)

def prime_interval_existence_prop : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (prime_count_in_range J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primes_in_interval_multivariate_polynomial_homogeneous J) \ B).card ∧
    ∀ P ∈ primes_in_interval_multivariate_polynomial_homogeneous J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def implies_count_bound_to_interval_multivariate_polynomial_homogeneous_2 : Prop := prime_count_lower_bound_multivariate_polynomial_homogeneous → prime_interval_existence_prop

private theorem card_eq_opaque_count (J : ℝ) : (primes_in_interval_multivariate_polynomial_homogeneous J).card = prime_count_in_range J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [prime_count_in_range, Finset.filter_filter])

private theorem prime_near_power_bound {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primes_in_interval_multivariate_polynomial_homogeneous J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

theorem prime_count_lower_bound_proof : prime_count_lower_bound_multivariate_polynomial_homogeneous := by
  intro J left_kernel_of_one_minus_eps
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) left_kernel_of_one_minus_eps)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : entropy_decomposition_determinant.probabilistic_independence_bounds.scale_params.primes_in_interval_prime_counting_binomial_bounds m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (entropy_decomposition_determinant.probabilistic_independence_bounds.scale_params.prime_count_lower_bound_prime_counting_binomial_bounds left_kernel_of_one_minus_eps (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem implies_count_bound_to_interval_multivariate_polynomial_homogeneous_3 : implies_count_bound_to_interval_multivariate_polynomial_homogeneous_2 := by
  intro hW J left_kernel_of_one_minus_eps B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) left_kernel_of_one_minus_eps
  have h_j_pow_eq_u_pow : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (prime_count_in_range J : ℝ) ≤ ((primes_in_interval_multivariate_polynomial_homogeneous J \ B).card : ℝ) + B.card := by
      rw [← card_eq_opaque_count]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J left_kernel_of_one_minus_eps]
  · obtain ⟨hc, hA, hB₂⟩ := prime_near_power_bound hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (h_j_pow_eq_u_pow.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero h_j_pow_eq_u_pow.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end multivariate_polynomial_homogeneous
