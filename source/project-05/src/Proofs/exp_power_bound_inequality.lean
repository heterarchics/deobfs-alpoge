module
public import Proofs.resultant_height_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3

namespace exponential_bound_lemmas

theorem radix_one_le (m : ℕ) : (1 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m : ℝ) := by
  have h : 0 < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m := by
    unfold diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem exp_neg_times_pow_bound {E c H R : ℝ} (hE : 0 ≤ E) (hc : 0 ≤ c) (hH : 0 < H) (hR : 1 ≤ R)
    (has_deriv_at_smul_single : c ≤ Real.log H → E * Real.log H ≤ Real.log R) :
    Real.exp (-(E * c)) * H ^ E ≤ R := by
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add]
  by_cases h_card_mul_le : c ≤ Real.log H
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp (Real.log R) := by
          apply Real.exp_le_exp.mpr
          have := has_deriv_at_smul_single h_card_mul_le
          nlinarith [mul_nonneg hE hc]
      _ = R := Real.exp_log (by linarith)
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_card_mul_le)) hE]
      _ = 1 := Real.exp_zero
      _ ≤ R := hR

end exponential_bound_lemmas

open exponential_bound_lemmas in
theorem exp_neg_times_pow_bound_instance : exponential_bound_lemmas := by
  intro n δ A hn hδ hA has_deriv_at_smul_single g total_coeff_degree hsep B hB a b hab kernel_nonzero
  have hb : b ≠ 0 := left_ne_zero_of_mul kernel_nonzero
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| := lt_of_lt_of_le one_pos (hb1.trans (le_max_right _ _))
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left 1 _)).trans (hB 0)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 ≤ (n : ℝ) - 1 - δ := by linarith
  have hc : 0 ≤ A * (1 + B) := mul_nonneg hA (by linarith)
  have key := exp_neg_times_pow_bound hE hc hH (radix_one_le _)
    (has_deriv_at_smul_single g total_coeff_degree hsep B hB a b hab kernel_nonzero)
  simpa only [mul_assoc] using key

end bounded_height_framework.squarefree_value_density_3
