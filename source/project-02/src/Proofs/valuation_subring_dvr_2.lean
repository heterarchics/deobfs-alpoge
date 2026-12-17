import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace finite_place_dvr

theorem valuation_subring_subset_preserves_property {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : admissible_growth 𝒜 T) (hST : S ⊆ T) : admissible_growth 𝒜 S := by
  intro c hc
  obtain ⟨J, left_kernel_of_one_minus_eps, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP next_witness => left_kernel_of_one_minus_eps f hf P (hST hP) next_witness, hu⟩

theorem localization_is_dvr_localization_dvr {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have ordered_pair : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst ordered_pair
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end finite_place_dvr

theorem finite_place_dvr : implies_multi_hypothesis_a_field_extension_valuation_2 := by
  intro b h_mem_iterated_kernel kernel_intersection_below_degree mem_iterated_kernel_iff ta F _ _ P w O j hO hj cone_satisfaction
  have := finite_place_dvr.localization_is_dvr_localization_dvr w O hO
  obtain ⟨𝒳, Z, t, i, z, aeval_homogeneous_scaling_span_integrality_transcendence, log_height_div, hpb, hci, het, hpre⟩ := cone_satisfaction
  obtain ⟨hint, e, he, hloc⟩ := mem_iterated_kernel_iff F P.C O 𝒳 t i aeval_homogeneous_scaling_span_integrality_transcendence hpb
  have := b.smooth_rel_dim1_property_2 F P.C O 𝒳 t i aeval_homogeneous_scaling_span_integrality_transcendence hpb
  obtain ⟨𝒜, witness_second_sep, h_cong_lift⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, nonvanishing_product_lambda_action_and_filtration, h_ramification_bound⟩ := b.words' F P.C
  obtain ⟨eL, h_cast_ne_zero⟩ := (b.valuation_local_props F P.C).2
  have mv_poly_bounded : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = stalk_image_subring y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (h_cast_ne_zero y).1.symm)
  have hinj : ∀ y y' : P.C.X, stalk_image_subring y = stalk_image_subring y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((h_cast_ne_zero y).1.trans (h.trans (h_cast_ne_zero y').1.symm)))
  refine h_mem_iterated_kernel F P.C.field P.C.genus_2 w O j hO hgen hj.1 𝒜 (nonvanishing_product_lambda_action_and_filtration P.x).1 (existence_valuation_subring_bundle (P.Δ : Set P.C.X)) witness_second_sep
    (fun f => (hj.2 f).trans (by rw [← h_ramification_bound P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = stalk_image_subring y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((h_ramification_bound P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((kernel_intersection_below_degree F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [mv_poly_bounded y W hW]
    exact (eL y).2
  · refine finite_place_dvr.valuation_subring_subset_preserves_property h_cong_lift ?_
    have key : ∀ y ∈ (insert P.x.sequence_term (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = stalk_image_subring y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' stalk_image_subring y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.sequence_term (Set.mem_insert _ _) _ (h_ramification_bound P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end bounded_height_framework.smooth_proper_integral_curve
