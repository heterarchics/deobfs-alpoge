module
public import Proofs.smooth_number_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem radical_bounded_by_prime_power {N P : ℕ} (hP : ∀ p ∈ N.primeFactors, p ≤ P) :
    radical_diophantine_approximation_height_bounds N ≤ 4 ^ P := by
  refine le_trans ?_ (primorial_le_four_pow P)
  refine Nat.le_of_dvd (primorial_pos P) ?_
  unfold radical_diophantine_approximation_height_bounds primorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  exact Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hP p hp)), Nat.prime_of_mem_primeFactors hp⟩

private theorem radical_at_least_one_valuation_height_bounds_5_3 (N : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds N :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem log_bound_by_binary_log {C : ℕ} (hC : 1 ≤ C) :
    Real.log C ≤ (Nat.log 2 C + 1 : ℕ) := by
  have hlt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
  have c_pos : (0 : ℝ) < C := by exact_mod_cast hC
  have hle : (C : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 C + 1) := by exact_mod_cast hlt.le
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_two_nonneg_2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  calc Real.log C ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 C + 1)) := Real.log_le_log c_pos hle
    _ = (Nat.log 2 C + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (Nat.log 2 C + 1 : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left h_log_two_nonneg (by positivity)
    _ = (Nat.log 2 C + 1 : ℕ) := mul_one _

private theorem log_four_at_most_two : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h4]
  linarith

theorem hillemann_pennycot_bound_proof : hillemann_pennycot_bound := by
  intro κ C hR g hg k N hN hcop h_bit_decode_eq
  set κ' := max (κ g k) 1
  set C' := max (C g k) 1
  have hκ' : 1 ≤ κ' := le_max_right _ _
  have hC' : 1 ≤ C' := le_max_right _ _
  have kernel_nonzero : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  set P := N.primeFactors.max' kernel_nonzero
  have p_mem_prime : P ∈ N.primeFactors := Finset.max'_mem _ _
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors p_mem_prime
  refine ⟨P, hPp, Nat.dvd_of_mem_primeFactors p_mem_prime, ?_⟩
  have delta_bound_hypothesis : (radical_diophantine_approximation_height_bounds N : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast radical_bounded_by_prime_power fun p hp => Finset.le_max' _ p hp
  have h_radical_ge_one : (1 : ℝ) ≤ radical_diophantine_approximation_height_bounds N := by exact_mod_cast radical_at_least_one_valuation_height_bounds_5_3 N
  have hbound : (N : ℝ) ≤ C' * (4 : ℝ) ^ (P * κ') := by
    calc (N : ℝ) ≤ C g k * (radical_diophantine_approximation_height_bounds N : ℝ) ^ (κ g k) := hR g hg k N (by omega) hcop h_bit_decode_eq
      _ ≤ C' * (radical_diophantine_approximation_height_bounds N : ℝ) ^ (κ g k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
      _ ≤ C' * (radical_diophantine_approximation_height_bounds N : ℝ) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_radical_ge_one (le_max_left _ _))
            (by positivity)
      _ ≤ C' * ((4 : ℝ) ^ P) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) delta_bound_hypothesis _) (by positivity)
      _ = C' * (4 : ℝ) ^ (P * κ') := by rw [pow_mul]
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h_c_prime_pos : (0 : ℝ) < C' := by exact_mod_cast hC'
  have log_bound_3 : Real.log N ≤ Real.log C' + (P * κ' : ℕ) * Real.log 4 := by
    have := Real.log_le_log h_pos_n hbound
    rwa [Real.log_mul h_c_prime_pos.ne' (by positivity), Real.log_pow] at this
  have h_log_bound_45 := log_bound_by_binary_log hC'
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hPp.one_lt.le
  have h4 : (P * κ' : ℕ) * Real.log 4 ≤ (P * κ' : ℕ) * 2 :=
    mul_le_mul_of_nonneg_left log_four_at_most_two (by positivity)
  have hLP : ((Nat.log 2 C' + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 C' + 1 : ℕ) : ℝ) * P := by
    nlinarith
  change Real.log N ≤ ((Nat.log 2 C' + 1 + 2 * κ' : ℕ) : ℝ) * P
  push_cast at log_bound_3 h_log_bound_45 h4 hLP ⊢
  nlinarith

end valuation_height_bounds_4
