import Proofs.empty_module_19703

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open bounded_height_framework.algebraic_number_theory_minkowski

namespace log_two_hr_nonneg_lemma

theorem log_two_hr_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end log_two_hr_nonneg_lemma

theorem opaque_implication_with_degree_bounds (indicator_nnreal_module_map_teichmuller : degree_bound_main_assembly.degree_lower_bound_with_prime_correction) : log_two_hr_nonneg_lemma := by
  intro A k E e he hR
  have h := indicator_nnreal_module_map_teichmuller A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := log_two_hr_nonneg_lemma.log_two_hr_nonneg E.H E.is_real_vector hR
  have hsq : 0 ≤ (E.is_real_vector : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
