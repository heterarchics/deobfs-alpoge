module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem bounded_counting_property_diophantine_approximation_bounds_3_3 : bounded_counting_property_diophantine_approximation_bounds_3_2 := by
  intro n r v hn hr hnr boolean_component_weight
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have norm_sq_le_bound : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : threshold_divisor r v = 1 := by rw [threshold_divisor, if_pos h]
    have he : adjusted_exponent_diophantine_approximation_bounds_3 r v = v := by rw [adjusted_exponent_diophantine_approximation_bounds_3, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, k_def⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : threshold_divisor r v = k := by rw [threshold_divisor, if_neg (not_le.mpr h), k_def]
    have hdm : r * k + v % r = v := by rw [k_def]; exact Nat.div_add_mod v r
    have infimum_related_value : v % r < r := Nat.mod_lt v (by omega)
    have h_r_le_r_prime : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [k_def]; exact (Nat.le_div_iff_mul_le (by omega)).2 h_r_le_r_prime
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : adjusted_exponent_diophantine_approximation_bounds_3 r v = r := by
      rw [adjusted_exponent_diophantine_approximation_bounds_3, hk]
      have transition_matrix_existence : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul transition_matrix_existence).2 hhi)
      · exact (Nat.le_div_iff_mul_le transition_matrix_existence).2 hlo
    have hrv : r ≤ v := by nlinarith
    have exists_orthogonal_nilpotent_element : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, exists_orthogonal_nilpotent_element, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast infimum_related_value
    have h_r_le_k_2 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h_log_ratio : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left h_log_ratio (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end bounded_height_framework.diophantine_approximation_bounds_2
