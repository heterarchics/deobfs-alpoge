import Proofs.submodule_rank_pair_property
import Proofs.semilinear_map_span_transfer

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField
open scoped NNReal

theorem lattice_galois_dedekind_chain_proof : prop_j_h_l_o_reduced_basis_valuation := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have h_semiconj_of_real := hT.aeval_intertwining
  have hconj := hT.conj
  have aeval_injective : LinearIndependent Ω (j ∘ e) := pair_semilinear_map_span.ring_equiv_preserves_linear_independence σ j h_semiconj_of_real hT.ind
  have log_height_rational_bound : ∀ N' : finite_intermediate_fields L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      number_field_p_adic_transfer N' ν e ∧ number_field_p_adic_transfer N' ν' (j ∘ e) := by
    intro N' hN' hG
    have h_scale_result : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => pair_semilinear_map_span.normal_extension_stable_under_sigma σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.analytic_clear_denominator (pair_semilinear_map_span.alg_equiv_conjugation_by_sigma AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [pair_semilinear_map_span.alg_equiv_conjugation_apply_formula] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.row_op_closed_property (pair_semilinear_map_span.alg_equiv_conjugation_by_sigma σ N.1 N'.1 γ h_scale_result) c' := fun x => by
        rw [hc', hbb', hc, pair_semilinear_map_span.alg_equiv_conjugation_apply_formula, AlgEquiv.apply_symm_apply]
      have h1 := pair_semilinear_map_span.cone_map_distributes_over_sum σ j h_semiconj_of_real a e
      have h2 := pair_semilinear_map_span.cone_map_distributes_over_sum σ j h_semiconj_of_real (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.analytic_clear_denominator _ c c' hm]
      simp [pair_semilinear_map_span.alg_equiv_conjugation_apply_formula]
  have h_det_bound_2 : ∀ b : ring_hom_data L t, has_orthogonal_basis b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.combined_axioms.1 c
    exact ⟨s, j ∘ f, pair_semilinear_map_span.span_preserved_under_semilinear_map σ j h_semiconj_of_real hf,
      pair_semilinear_map_span.minimal_vector_property_transfer σ j h_semiconj_of_real hc (hconj b c hc) hon⟩
  have h_admissible_norm_4 : admissible_norm ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨h_det_bound_2, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.combined_axioms hT.ind
    refine ⟨N', r, j ∘ e, rfl, (log_height_rational_bound N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact pair_semilinear_map_span.minimal_vector_property_transfer σ j h_semiconj_of_real hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨aeval_injective, h_admissible_norm_4, ?_, pair_semilinear_map_span.span_integer_charmemembership σ j h_semiconj_of_real e, ?_, log_height_rational_bound⟩
  · obtain ⟨hs, total_coeff_degree, -, -⟩ := hD.basis ν r e hT.combined_axioms hT.ind
    obtain ⟨-, h_deriv_degree_le, -, -⟩ := hD'.basis ν' r (j ∘ e) h_admissible_norm_4 aeval_injective
    rw [total_coeff_degree, h_deriv_degree_le]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [pair_semilinear_map_span.norm_invariant_under_semilinear_map σ j h_semiconj_of_real (hconj b b' hbb') e]
  · intro v frame_derivative_formula cons_le_sum_pairs
    have hs := (hD.line ν _ v hT.combined_axioms frame_derivative_formula cons_le_sum_pairs).1
    exact (hM.inv σ _ (fun b => neg_log (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end bounded_height_framework.reduced_basis_valuation.Pair
