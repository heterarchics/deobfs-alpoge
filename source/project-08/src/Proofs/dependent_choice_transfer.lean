module

public import Proofs.valuation_lifting_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial valuation_height_bounds_4.heights_valuations_kahler

namespace dependent_choice_transfer_2

theorem dependent_choice_transfer {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (h_frobenius_limit : witt_polynomial_data F K')
    (e : ι ≃ h_frobenius_limit.witt_polynomial_data_index_type) (f : ι → K') (hf : ∀ a, f a = h_frobenius_limit.s (e a)) (hreg : ∀ a, kaehler_differential_condition_heights_valuations_kahler F h_frobenius_limit.t (f a)) :
    h_frobenius_limit.basis_twist_valuation_condition := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end dependent_choice_transfer_2

open dependent_choice_transfer_2 in
theorem namespace_instance_valuation_transcendence_main : dependent_choice_transfer_2 := by
  intro h_nonvanishing_frame h_intro_63 h_bound_57 theta_span_submodule h_analytic_solution matrix_reduction k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, h_basis, h_cover_6⟩ := h_bound_57 k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', h_equiv_2⟩ := h_nonvanishing_frame k K G t y 𝓑 hG h_basis
  obtain ⟨Γ₂, proof_x⟩ := h_intro_63 h_analytic_solution matrix_reduction k K G t y 𝓑 hK hG h_basis h_cover_6 Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : has_basis_decomposition z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : has_basis_decomposition z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, over_field, hwt, hwy, hreg⟩ := proof_x F z hz₂ K' t' y' hG'
  obtain ⟨h_frobenius_limit, e, obtain_eq, hs⟩ := h_equiv_2 F z hz₁ K' t' y' hG' w hw over_field hwt hwy
  have aeval_homogeneous_scaling_span_integrality_transcendence : h_frobenius_limit.basis_twist_valuation_condition :=
    dependent_choice_transfer h_frobenius_limit e (fun a => w.val (𝓑.s a)) hs (fun a => obtain_eq ▸ hreg a)
  rw [((theta_span_submodule F K' h_frobenius_limit).2.2.2.1 aeval_homogeneous_scaling_span_integrality_transcendence), ((theta_span_submodule k K 𝓑).2.2.2.1 h_cover_6), Fintype.card_congr e]

end bounded_height_framework.valuation_transcendence_main
