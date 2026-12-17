import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem alg_elem_separating_finite_set {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hM : integral_valuation_structure L t) :
    ∀ s : Finset Ω, (∀ c ∈ s, c ≠ 0) → generic_valuation_property fun b : ring_hom_data L t => ∀ c ∈ s, b.1 c = 1 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, one_ne_zero, fun b _ c hc => by simp at hc⟩
  | @insert c s hcs ih =>
    intro h
    have h1 : generic_valuation_property fun b : ring_hom_data L t => b.1 c = 1 := ⟨c, h c (Finset.mem_insert_self c s), fun b hb => hb⟩
    have h2 := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    obtain ⟨a, ha, hab⟩ := hM.both _ _ h1 h2
    refine ⟨a, ha, fun b hb d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact (hab b hb).1
    · exact (hab b hb).2 d hd

theorem valuation_offdiag_equivalence_valuation_residue_field_approximation_2 : valuation_offdiag_equivalence_statement := by
  intro hA hG hS L Ω F _ _ _ _ _ _ t ht x B
  have hM := hA.mean L Ω t ht
  obtain ⟨a0, ha0, hab⟩ := alg_elem_separating_finite_set hM ((B.offDiag.image fun π => π.2 - π.1) ∪ B.filter (· ≠ 0)) (by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hc
      exact sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
    · exact (Finset.mem_filter.1 hc).2)
  refine ⟨a0, ha0, fun b hb π hπ w => ?_⟩
  have frame_derivative_formula := hS L Ω t ht b
  have cubic_diophantine_bound_for_helper_fn := hab b hb
  obtain ⟨h1, h2, kernel_nonzero⟩ := Finset.mem_offDiag.1 hπ
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Ne.symm kernel_nonzero)
  have hbc : b.1 (π.2 - π.1) = 1 := cubic_diophantine_bound_for_helper_fn _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨π, hπ, rfl⟩))
  have hba : b.1 π.1 ≤ 1 := by
    by_cases h0 : π.1 = 0
    · simp [h0]
    · exact (cubic_diophantine_bound_for_helper_fn _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h0⟩))).le
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  constructor
  · intro hw
    have := ((hG L Ω F b.1 frame_derivative_formula w (affine_ratio_map x π.1 π.2)).2 hw).2.2.2 (π.2 - π.1) π.1 hbc hba
    have e : algebraMap Ω F (π.2 - π.1) * affine_ratio_map x π.1 π.2 + algebraMap Ω F π.1 = x := by
      simp only [affine_ratio_map]
      field_simp
      ring
    rwa [e] at this
  · intro hw
    have := ((hG L Ω F b.1 frame_derivative_formula w x).2 hw).2.2.2 (π.2 - π.1)⁻¹ (-π.1 / (π.2 - π.1))
      (by rw [map_inv₀, hbc, inv_one]) (by rw [map_div₀, Valuation.map_neg, hbc, div_one]; exact hba)
    have e : algebraMap Ω F (π.2 - π.1)⁻¹ * x + algebraMap Ω F (-π.1 / (π.2 - π.1)) = affine_ratio_map x π.1 π.2 := by
      simp only [affine_ratio_map, map_inv₀, map_div₀, map_neg]
      field_simp
      ring
    rwa [e] at this

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
