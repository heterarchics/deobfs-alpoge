module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace uniform_implies_main

theorem one_le_max_abs {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact hb1.trans (le_max_right _ _)

theorem exists_small_reciprocal {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) ≤ ε ∧ 1 / ((t : ℝ) + 1) ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨t, ht.le, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

theorem radix_one_le (m : ℕ) : (1 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m : ℝ) := by
  have h : 0 < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m := by
    unfold diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem log_coeff_le_sum_log_coeffs (f : ℤ[X]) (i : ℕ) :
    Real.log (max 1 |(f.coeff i : ℝ)|) ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|) := by
  have hnn : ∀ j ∈ Finset.range (f.natDegree + 1), 0 ≤ Real.log (max 1 |(f.coeff j : ℝ)|) :=
    fun j _ => Real.log_nonneg (le_max_left _ _)
  by_cases hi : i ≤ f.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simpa using Finset.sum_nonneg hnn

end uniform_implies_main

open uniform_implies_main in
theorem resultant_lower_bound_implies_main_universally : ∀ (hypothesis_h : exponential_bound_lemmas), uniform_implies_main := by
  intro hR hI f hsep ε hε
  by_cases hn : f.natDegree < 2
  · refine ⟨1, one_pos, fun a b _ kernel_nonzero => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul kernel_nonzero
    have hn1 : (f.natDegree : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs hb) (by linarith)).trans (radix_one_le _)
  · have hn2 : 2 ≤ f.natDegree := not_lt.mp hn
    obtain ⟨t, h_mem_ioo, height_eq_one_when_in_ring⟩ := exists_small_reciprocal hε
    obtain ⟨A, hA, has_deriv_at_smul_single⟩ := hI f.natDegree t hn2
    set δ : ℝ := 1 / ((t : ℝ) + 1)
    set B : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|)
    refine ⟨Real.exp (-(((f.natDegree : ℝ) - 1 - δ) * A * (1 + B))), Real.exp_pos _, fun a b hab kernel_nonzero => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul kernel_nonzero
    have key := hR f.natDegree δ A hn2 height_eq_one_when_in_ring hA has_deriv_at_smul_single f rfl hsep B (log_coeff_le_sum_log_coeffs f) a b hab kernel_nonzero
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_max_abs hb) (by linarith)) (Real.exp_pos _).le

end bounded_height_framework.squarefree_value_density_3
