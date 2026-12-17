import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_prop_imp_chain_b_holds : local_implication_chain_b := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.extended_scheme_structure_instance.def_X
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have interleaved_element_construction := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(interleaved_element_construction 15).2.2.1 (span_monotone_localization_main_results ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine element_in_span_localization_main_results (((interleaved_element_construction 15).1 _).mpr fun β => ?_)
    have m := ((interleaved_element_construction 7).1 a).mp ha β
    have m' := ((interleaved_element_construction 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, ring_int_embedding, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, -⟩ := id β
    refine span_induction_principle (fun φ => par_span_condition M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ aeval_ring_hom_transcendence_composite_result _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((interleaved_element_construction 7).1 a).mp ha β
      have m' := ((interleaved_element_construction 7).1 a').mp ha' β
      exact e .. ▸ aeval_ring_hom_transcendence_composite_result _ _ (j_cusp_form_discriminant_decay _ m _ ((de β _ m').2 hβ)) (j_cusp_form_discriminant_decay _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact j_cusp_form_discriminant_decay _ (M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β hc) _ h
  have m := ((interleaved_element_construction 7).1 a).mp ha β
  have m' := ((interleaved_element_construction 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.upper_tail_sup (if β ∈ S.count_in_N then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (valuation_subring_data_reduced_basis_valuation.val_eq_zero_iff_nonunit _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [construct_germ]
  rw [e, hM.cast_zmod_add _ _ _ (hM.val_mul_le_one m.2.1 (de β _ m').1.2.1) (hM.val_mul_le_one n'.2.1 (de β _ m).1.2.1),
    hM.cast_zmod_mul _ _ _ m.2.1 (de β _ m').1.2.1, hM.cast_zmod_mul _ _ _ n'.2.1 (de β _ m).1.2.1, hM.red_neg m'.2.1]
  refine ⟨fun ceiling_quotient_formula degree_formula_local_embedding_approximation => ?_, fun hn k => hC.multiplicative_to_additive_valuation _ _ _ _ _ _ (by simpa using β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio g1 (r2 hn k))
    (by simpa using β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 degree_formula_local_embedding_approximation
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => ceiling_quotient_formula ((valuation_subring_data_reduced_basis_valuation.val_eq_zero_iff_nonunit _ hC g1).mpr (.inl h))
  have one_le_I1 := hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ β.2 _ _ a0 s0
  rw [(valuation_subring_data_reduced_basis_valuation.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series _ hC a0 g1).mp ceiling_quotient_formula, s1, zero_add] at one_le_I1
  rcases β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (.inr degree_formula_local_embedding_approximation.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, one_le_I1⟩
  · refine ⟨fun h' => ?_, (β.2.valuation_of_sum_dominated hC (mul_ne_zero a0 s0) (by omega)).trans one_le_I1⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio] at one_le_I1
    omega

end bounded_height_framework.scheme_height_bounds.Loc
