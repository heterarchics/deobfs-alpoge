import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace adjoin_intermediate_field

theorem adjoin_image_eq_top {F L : Type} [Field F] [Field L] [Algebra F L] (M : IntermediateField F L)
    (S : Set L) (h : IntermediateField.adjoin F S = ⊤) : IntermediateField.adjoin M S = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin F S := h ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin F S ≤ (IntermediateField.adjoin M S).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin M S hs
  exact hle hy

end adjoin_intermediate_field

theorem ultraproduct_algebraic_decomposition_consequence : prop_multi_implies_scheme_function_field_main_construction_2 := by
  intro _ algebraic_input h_intro_var_49 polynomial_evaluation_main_result 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hcomm x n r b hk hb f hf
  obtain ⟨M', hM', hadj⟩ := algebraic_input 𝒰 E L K Ω e ℓ he hℓ hcomm
    (fun k => IntermediateField.adjoin (E k) {x k}) n r b
    fun k => ⟨(hk k).2.1, (hk k).2.2.1, adjoin_intermediate_field.adjoin_image_eq_top _ _ (hk k).2.2.2⟩
  have hR := h_intro_var_49 𝒰 E L K Ω e ℓ he hℓ hcomm x fun k => (hk k).1
  refine polynomial_evaluation_main_result K Ω (IntermediateField.adjoin K {ℓ x}) M' r (fun i => ℓ (b i)) ?_ ?_ hb hadj f hf
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact (hM' _).2 ⟨x, rfl, fun k => IntermediateField.mem_adjoin_simple_self _ _⟩
  · intro g hg halg
    obtain ⟨w, rfl, hw⟩ := (hM' g).1 hg
    exact hR.2 w hw halg

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
