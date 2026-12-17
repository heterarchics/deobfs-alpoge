import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem divisor_data.derivation_negation_rule {k F : Type} [Field k] [Field F] [Algebra k F] (D : divisor_data k F) :
    D.degree_2 = (-D).derivation_negativity_degree - D.derivation_negativity_degree := by
  unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem implication_chain_of_six_propositions_reduced_basis_valuation : prop_implication_chain_1 := by
  intro h_product_bound_6 morphism_evaluation_at_points hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : property_closed_under_division k (algebraMap k F c) = 0 := by
      ext P
      rw [valuation_agrees_with morphism_evaluation_at_points ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : property_closed_under_division k a⁻¹ = -property_closed_under_division k a := by
    ext P
    rw [valuation_agrees_with morphism_evaluation_at_points (inv_ne_zero ha), Finsupp.neg_apply, valuation_agrees_with morphism_evaluation_at_points ha, P.valuation_inv_negates hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [divisor_data.derivation_negation_rule, ← hneg, (h_product_bound_6 k F a⁻¹ hinv).2, (h_product_bound_6 k F a hcst).2, hadj]
  ring

end bounded_height_framework.reduced_basis_valuation
