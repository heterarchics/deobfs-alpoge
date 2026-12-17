import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_main_theorem_instance : main_implication_10 := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf left_kernel_of_one_minus_eps
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.degree_parity_cond E hE.pair_to_index.1
  have group_span_via_action := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.count_in_N := fun β h => (Finset.mem_filter.mp (hE.pair_to_index.1 h)).1
  obtain ⟨u, hu, v, frame_derivative_formula, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.degree_parity_cond 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact group_span_via_action γ 1 (M.ring T.extended_scheme_structure_instance.def_X γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.action_membership_equiv.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine group_span_via_action γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (left_kernel_of_one_minus_eps γ) fun h => ?_
      have := left_kernel_of_one_minus_eps _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.cond_reduced_basis_2 L Ω F t₀ hB X b S M hM.pre γ
        (S.action_membership_equiv.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact construction_additive (linear_map_preserves_span_localization_main_results (.mulRight Ω u) (fun a h => element_in_span_localization_main_results (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (linear_map_preserves_span_localization_main_results (.mulRight Ω v) (fun a h => element_in_span_localization_main_results (by exact ⟨a, h, v, frame_derivative_formula, rfl⟩)) ht)

end bounded_height_framework.scheme_height_bounds.Loc
