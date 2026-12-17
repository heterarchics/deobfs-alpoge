module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

private lemma one_le_radical_value (m : ℕ) : (1 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m : ℝ) := by
  have h : 0 < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m := by
    unfold diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

private lemma one_le_max_abs (a b : ℤ) (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact le_max_of_le_right h

private lemma ceiling_reciprocal_bound (ε : ℝ) (hε : 0 < ε) : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
  have ht : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma log_inequality_with_constant (H : ℝ) (hH : 2 ≤ H) : 1 + Real.log H ≤ (1 + 1 / Real.log 2) * Real.log H := by
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have h : 1 ≤ Real.log H / Real.log 2 := (one_le_div h_log_two_nonneg).mpr hle
  have e : (1 + 1 / Real.log 2) * Real.log H = Real.log H + Real.log H / Real.log 2 := by ring
  rw [e]
  linarith

theorem uniform_height_bound_base_case : uniform_height_bound_conjecture_squarefree_value_density_3 := by
  intro cubic_diophantine_bound_for_helper_fn q ε hε
  rcases lt_or_ge q 2 with hq | hq
  · refine ⟨0, ?_⟩
    intro f _ _ H _ _ a b _ kernel_nonzero
    have hb : b ≠ 0 := left_ne_zero_of_mul kernel_nonzero
    have exp_nilpotent_intertiner : (q : ℝ) - 1 - ε ≤ 0 := by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hq
      linarith
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs a b hb) exp_nilpotent_intertiner
      _ ≤ H ^ (0 : ℝ) * (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) := by
          rw [Real.rpow_zero, one_mul]
          exact one_le_radical_value _
  · obtain ⟨A', hA', has_deriv_at_smul_single⟩ := cubic_diophantine_bound_for_helper_fn q ⌈1 / ε⌉₊ hq
    refine ⟨q * A' * (1 + 1 / Real.log 2), ?_⟩
    intro f hsep total_coeff_degree H hH hcoeff a b hab kernel_nonzero
    have hb : b ≠ 0 := left_ne_zero_of_mul kernel_nonzero
    have hM := one_le_max_abs a b hb
    have delta_bound_hypothesis := one_le_radical_value (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs
    have h_delta_bound_5 := ceiling_reciprocal_bound ε hε
    set M := max |(a : ℝ)| |(b : ℝ)|
    set δ := 1 / ((⌈1 / ε⌉₊ : ℝ) + 1)
    set A := (q : ℝ) * A' * (1 + 1 / Real.log 2) with ha_def_2
    set R := (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ)
    have h_delta_nonneg : 0 ≤ δ := by positivity
    have h_log_nonneg_2 : 0 ≤ Real.log M := Real.log_nonneg hM
    have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have log_bound_5 : 0 ≤ Real.log H := (Real.log_pos (by linarith)).le
    have h_log_pow_eq : 0 ≤ Real.log R := Real.log_nonneg delta_bound_hypothesis
    have h_poly_coeff_nonneg : 0 ≤ A := by positivity
    have hB : ∀ i, Real.log (max 1 |(f.coeff i : ℝ)|) ≤ Real.log H := fun i =>
      Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (hcoeff i))
    have key : ((q : ℝ) - 1 - ε) * Real.log M ≤ A * Real.log H + Real.log R := by
      have hs : ((q : ℝ) - 1 - ε) * Real.log M ≤ ((q : ℝ) - 1 - δ) * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith) h_log_nonneg_2
      have h_subgroup_le : 0 ≤ A * Real.log H := mul_nonneg h_poly_coeff_nonneg log_bound_5
      rcases le_or_gt (A' * (1 + Real.log H)) (Real.log M) with h_det_norm_lower_bound | h_j_bound_5
      · have h := has_deriv_at_smul_single f total_coeff_degree hsep (Real.log H) hB a b hab kernel_nonzero h_det_norm_lower_bound
        linarith
      · have h1 : ((q : ℝ) - 1 - δ) * Real.log M ≤ q * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith) h_log_nonneg_2
        have h2 : (q : ℝ) * Real.log M ≤ q * (A' * (1 + Real.log H)) :=
          mul_le_mul_of_nonneg_left h_j_bound_5.le (Nat.cast_nonneg q)
        have h3 : (q : ℝ) * A' * (1 + Real.log H) ≤ (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) :=
          mul_le_mul_of_nonneg_left (log_inequality_with_constant H hH) (mul_nonneg (Nat.cast_nonneg q) hA')
        have e1 : (q : ℝ) * (A' * (1 + Real.log H)) = (q : ℝ) * A' * (1 + Real.log H) := by ring
        have e2 : (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) = A * Real.log H := by
          rw [ha_def_2]; ring
        linarith
    have m_pos_x : 0 < M := by linarith
    have h_h_pos : 0 < H := by linarith
    have h_r_nonneg : 0 < R := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos m_pos_x _) (mul_pos (Real.rpow_pos_of_pos h_h_pos _) h_r_nonneg),
      Real.log_rpow m_pos_x, Real.log_mul (Real.rpow_pos_of_pos h_h_pos _).ne' h_r_nonneg.ne', Real.log_rpow h_h_pos]
    exact key

end bounded_height_framework.squarefree_value_density_3
