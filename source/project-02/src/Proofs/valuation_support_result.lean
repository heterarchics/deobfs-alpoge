import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem main_result_129 : three_hypotheses_to_valuation_finite_support := by
  intro hB hM hC k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    convert Set.finite_empty
    ext P
    simp [hC k F P c hc]
  push_neg at hcst
  have h_finite_submodule_base : ∀ b : F, (∀ c : k, b ≠ algebraMap k F c) → {P : valuation_subring_data_reduced_basis_valuation k F | 0 < P.to_fin_conversion b}.Finite := by
    intro b hb
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin k {b}) F + 1)
    have h1 := hB k F b S hb
    have h2 : (S.card : ℤ) ≤ ∑ P ∈ S, max 0 (P.to_fin_conversion b) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro P h_weighted_homog_sum
      have := hS h_weighted_homog_sum
      simp only [Set.mem_setOf_eq] at this
      push_cast
      omega
    rw [hcard] at h2
    push_cast at h2
    omega
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have ha0 : a ≠ 0 := ha
  apply ((h_finite_submodule_base a hcst).union (h_finite_submodule_base a⁻¹ hinv)).subset
  intro P hP
  simp only [Set.mem_setOf_eq, Set.mem_union] at hP ⊢
  rw [P.valuation_inv_negates hM ha0]
  omega

end bounded_height_framework.reduced_basis_valuation
