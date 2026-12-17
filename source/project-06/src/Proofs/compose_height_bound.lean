import Proofs.number_field_height_bound_3

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data conductor_sum existence_of_auxiliary_data_solution_point_auxiliary_data sub_equiv_mapped_inductive)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3 bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.valuation_height_estimates

private theorem compose_preserves_property {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : bounded_rational_expression g (w ∘ f) v) : bounded_rational_expression g w v := by
  obtain ⟨p, q, hp, hq, kernel_nonzero, heq⟩ := h
  refine ⟨rename f p, rename f q, polynomial_l1_norm_height.degree_bound_rename_injective hp f, polynomial_l1_norm_height.degree_bound_rename_injective hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem opaque_implication_number_field_height_bound (h₁ : height_bound_prop_number_field_height_bound) (h₂ : house_of_one_basic) : main_number_field_estimate := by
  intro a G G' reduce_polynomial_identity_to_S F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha h_extra_17 ρ hρ 𝒮 c t ϑ Λ₀ Λ htx h_intro_68 le_max_left_2 hΛ hc hreg hypothesis_name hq h_reg_3
    z' hz' h_deformation norm_product_bound
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := lift_double_iterate_lower_bound reduce_polynomial_identity_to_S g (card γ) (card σ) r 𝓛.s h_intro_68.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have h_threshold_pos : bounded_rational_expression (G g) w ϑ := by
      refine compose_preserves_property (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      h_intro_68.2.1 h_intro_68.2.2.1 (h_intro_68.2.2.2.1 l) h_threshold_pos hreg
    exact approx_monotone_in_bound_v2 hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A h_extra_17 ρ hρ 𝒮 c t ϑ htx hypothesis_name h_reg_3 z' Λ (le_max_left_2.trans hΛ) h_deformation fun b => ?_
    refine ⟨(norm_product_bound b).1, fun I v hI boolean_component_weight l => ⟨((norm_product_bound b).2 I v hI boolean_component_weight l).1, fun w hw => ?_⟩⟩
    exact (((norm_product_bound b).2 I v hI boolean_component_weight l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
