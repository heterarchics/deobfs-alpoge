import Proofs.trace_valuation_height_bound
import Proofs.ring_hom_evaluation_commutes

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
open bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.ring_hom_evaluation_commutes
open Fintype (card)

theorem main_result_secondary_hypothesis_chain : secondary_hypothesis_chain := by
  intro h_matrix_identity_3 F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ h_total_degree_bound_7 Ω hz sym_implies h_triple_implication h_deformation
  classical
  obtain ⟨β, hβ⟩ := h_matrix_identity_3 F E γ (Algebra.adjoin F (y : Set E)) Ω sym_implies h_triple_implication
  set c' : γ → E := algebraMap F E ∘ c
  let list_to_fin_function : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.partial_derivative_log_ratio c' t₀ h_total_degree_bound_7 (Sum.elim (list_to_fin_function p) 0) (.inl i)
  have eventually_near_zero_2 : ∀ b, (fun i => 𝒮.partial_derivative_log_ratio c' t₀ h_total_degree_bound_7 (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • list_to_fin_function (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.partial_derivative_log_ratio c' t₀ h_total_degree_bound_7 (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, s_eval_fintype_linear_comb]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨h_equiv_data, h_span_reduction⟩ := finite_rank_span_reduction (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (h_equiv_data b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [surjectivity_iff_matrix] at h_deformation ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (h_deformation v)
    refine (Submodule.span_le.2 ?_).trans (h_span_reduction.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact eventually_near_zero_2 b
    · congr 2
      funext b i
      dsimp only
      cases h_equiv_data b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (zero_input_gives_zero 𝒮 c' t₀ h_total_degree_bound_7 _).symm
      | some p => rfl

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
