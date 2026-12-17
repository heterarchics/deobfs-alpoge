module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace no_large_n_under_conditions

theorem radical_pow_le_base {m N : ℕ} (hm : 0 < m) (hN : N ≠ 0) : radical_diophantine_approximation_height_bounds (m ^ N) ≤ m := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow m hN]
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem power_component_bound {κ C N A B A' B' : ℕ} (h : bounded_coefficient_property_valuation_height_bounds_5 4 κ C) (hN : N ≠ 0)
    (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B')
    (hsum : A ^ N + B ^ N = A' ^ N + B' ^ N)
    (hg : Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1)
    (boolean_component_weight : no_proper_subsum_zero ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N])
    (i : Fin 4) : (![A, B, A', B'] i) ^ N ≤ C * (A * B * A' * B') ^ κ := by
  have vec_zero : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 0 = (A : ℤ) ^ N := rfl
  have h_vec_component : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 1 = (B : ℤ) ^ N := rfl
  have indep_pair_vec_cons : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 2 = -(A' : ℤ) ^ N :=
    rfl
  have fin3_vec_cons_eq_id : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 3 =
      -(B' : ℤ) ^ N := rfl
  have hz : ∑ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j = 0 := by
    rw [Fin.sum_univ_four, vec_zero, h_vec_component, indep_pair_vec_cons, fin3_vec_cons_eq_id]
    have : ((A ^ N + B ^ N : ℕ) : ℤ) = ((A' ^ N + B' ^ N : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    linarith
  have H_product_rule : (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs =
      (A * B * A' * B') ^ N := by
    rw [Fin.prod_univ_four, vec_zero, h_vec_component, indep_pair_vec_cons, fin3_vec_cons_eq_id]
    have : (A : ℤ) ^ N * (B : ℤ) ^ N * -(A' : ℤ) ^ N * -(B' : ℤ) ^ N =
        ((A * B * A' * B' : ℕ) : ℤ) ^ N := by
      push_cast; ring
    rw [this, Int.natAbs_pow, Int.natAbs_natCast]
  have hP : 0 < A * B * A' * B' := by positivity
  have delta_bound_hypothesis : (radical_diophantine_approximation_height_bounds (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs
      : ℝ) ≤ (A * B * A' * B' : ℕ) := by
    rw [H_product_rule]; exact_mod_cast radical_pow_le_base hP hN
  have hi := h _ hz hg boolean_component_weight i
  rw [Real.rpow_natCast] at hi
  have hle : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| ≤
      (C : ℝ) * ((A * B * A' * B' : ℕ) : ℝ) ^ κ :=
    hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) delta_bound_hypothesis κ)
      (Nat.cast_nonneg _))
  have hc : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| =
      ((![A, B, A', B'] i) ^ N : ℕ) := by
    fin_cases i <;> simp [abs_pow]
  rw [hc] at hle
  exact_mod_cast hle

end no_large_n_under_conditions

open no_large_n_under_conditions in
theorem no_large_n_under_conditions_main : no_large_n_under_conditions := by
  intro κ C h N A B A' B' hA hB hA' hB' h_le_a hsum hg boolean_component_weight h_factorial_bound_2
  have hN : N ≠ 0 := by omega
  have hb := power_component_bound h hN hA hB hA' hB' hsum hg boolean_component_weight
  set M := max (max A B) (max A' B') with matrix_def_proof
  have h_extra_34 : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have b_mul_m_eq_one : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have a_prime_leq_m : A' ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_max : B' ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMN : M ^ N ≤ C * (A * B * A' * B') ^ κ := by
    rcases max_choice (max A B) (max A' B') with h1 | h1 <;> rw [matrix_def_proof, h1]
    · rcases max_choice A B with h2 | h2 <;> rw [h2]
      · exact hb 0
      · exact hb 1
    · rcases max_choice A' B' with h2 | h2 <;> rw [h2]
      · exact hb 2
      · exact hb 3
  have hP : A * B * A' * B' ≤ M ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h_extra_34 b_mul_m_eq_one) a_prime_leq_m) h_le_max
    simpa [pow_succ, mul_assoc] using this
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : A = A' := by omega
    exact h_le_a this
  have m_le_m_sq : M ^ N ≤ C * M ^ (4 * κ) := by
    calc M ^ N ≤ C * (A * B * A' * B') ^ κ := hMN
      _ ≤ C * (M ^ 4) ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP κ)
      _ = C * M ^ (4 * κ) := by rw [← pow_mul]
  have hsplit : M ^ N = M ^ (4 * κ) * M ^ (N - 4 * κ) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < M ^ (4 * κ) := by positivity
  have hle : M ^ (N - 4 * κ) ≤ C := by
    rw [hsplit, mul_comm C] at m_le_m_sq
    exact Nat.le_of_mul_le_mul_left m_le_m_sq hpos
  have h2 : 2 ^ (C + 1) ≤ M ^ (N - 4 * κ) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hM2 _)
  have hC : C < 2 ^ (C + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num)
    (by omega))
  omega

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
