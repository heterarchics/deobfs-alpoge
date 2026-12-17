import Proofs.martingale_pair_orthogonality

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

open special_set_pair_structure in
theorem prop_eleven_hypothesis_chain_result : prop_implication_chain_11 := by
  intro _ _ main_implication_20 hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ over_field
  have add_order_eq_n : ∀ (f : F) (γ γ' : S.dependent_pair_type), γ = γ' → γ.2.to_fin_conversion (M.red γ.1 f) = γ'.2.to_fin_conversion (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have h_filtration_preserved : ∀ β : D.extend_system.dependent_pair_type, (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T → S.val (S.H_dominates_image (S.subtype_to_base T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.subtype_to_base T (D.H_dominates_image β) = S.next T (S.subtype_to_base T β) := D.spec β
    have h2' : M.v (S.subtype_to_base T (D.H_dominates_image β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T
    · have hf : S.subtype_to_base T (D.H_dominates_image β) = S.tail_span (S.subtype_to_base T β) := hs.trans (next_equals_when_projected_in_T hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.minimal_poly_product D sp p).Over x β), x.to_fin_conversion a) =
          ∑ᶠ (x) (_ : M.involution_group (S.H_dominates_image (S.subtype_to_base T β)).1 x), x.to_fin_conversion a :=
        finsum_congr fun x => by rw [propext ((over_field β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.extend_system.count_in_N ↔ S.tail_span (S.subtype_to_base T β) ≠ S.subtype_to_base T β := by
        rw [D.extend_system.mem_onepoint_image_iff]
        constructor
        · intro h e; apply h; apply next_map_injective; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.subtype_to_base T) e
      rw [hsum, main_implication_20 L Ω F t hB X b S M hM _ (projected_in_T_implies_special (η := S.subtype_to_base T β) β.1.2 hj) (h_filtration_preserved β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.extend_system.count_in_N
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (add_order_eq_n _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.subtype_to_base T (D.H_dominates_image β) = S.H_dominates_image (S.subtype_to_base T β) := hs.trans (next_equals_when_projected_outside_T hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.minimal_poly_product D sp p).Over x β), x.to_fin_conversion a) =
          ∑ᶠ (x) (_ : M.Over x (S.subtype_to_base T β)), x.to_fin_conversion a :=
        finsum_congr fun x => by rw [propext ((over_field β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.extend_system.count_in_N ↔ S.subtype_to_base T β ∈ S.count_in_N := by
        rw [D.extend_system.mem_onepoint_image_iff, S.mem_onepoint_image_iff]
        constructor
        · intro h e; apply h; apply next_map_injective; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.subtype_to_base T) e
      rw [hsum, hM.slope (S.subtype_to_base T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.extend_system.count_in_N
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (add_order_eq_n _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have transcendence_basis_nonzero_aeval : ∀ h_gamma_nonneg : S.dependent_pair_type, h_gamma_nonneg.1 ∈ T → M.computable_with_exp_bound h_gamma_nonneg = M.computable_with_exp_bound γ → ∃ β, ∀ a ∈ (M.minimal_poly_product D sp p).computable_with_exp_bound β, w a ≤ 1 := by
      intro h_gamma_nonneg h0 hO
      obtain ⟨δ, hδ, h_delta_nonneg⟩ := special_set_covers_T hT h0
      have delta_in_t : δ.1 ∈ T := by rw [h_delta_nonneg]; exact h0
      refine ⟨lift_to_non_T_sigma (γ := S.H_dominates_image δ) (hT.union_translated_tiles δ hδ delta_in_t), fun a ha => ?_⟩
      obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ := ha
      have hj : (S.H_dominates_image (S.H_dominates_image δ)).1 ∈ T := by rw [S.involution_is_identity]; exact delta_in_t
      have hj' : (S.H_dominates_image (S.subtype_to_base T (lift_to_non_T_sigma (γ := S.H_dominates_image δ) (hT.union_translated_tiles δ hδ delta_in_t)))).1 ∈ T := hj
      have hf : S.subtype_to_base T (D.H_dominates_image (lift_to_non_T_sigma (γ := S.H_dominates_image δ) (hT.union_translated_tiles δ hδ delta_in_t))) = S.tail_span (S.H_dominates_image δ) :=
        (D.spec _).trans (next_equals_when_projected_in_T hj')
      have h_projection_2 : M.v (S.tail_span (S.H_dominates_image δ)).1 a ≤ 1 := by
        have := analytic_equiv_property_implication
        change M.v (S.subtype_to_base T (D.H_dominates_image (lift_to_non_T_sigma (γ := S.H_dominates_image δ) (hT.union_translated_tiles δ hδ delta_in_t)))).1 a ≤ 1 at this
        rwa [hf] at this
      have h_nonzero_points_sum : ∀ x, M.involution_group (S.H_dominates_image (S.H_dominates_image δ)).1 x → x.upper_tail_sup 0 a := fun x hx =>
        imaginary_part_inequality x (((over_field _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.H_dominates_image δ) (S.action_membership_equiv.mpr hδ) (h_filtration_preserved _ hj') a h_nonzero_points_sum main_implication_one_holds_number_theoretic_transfer h_projection_2 h_gamma_nonneg
        (by rw [S.involution_is_identity, h_delta_nonneg])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact transcendence_basis_nonzero_aeval γ h1 rfl
    by_cases h2 : (S.H_dominates_image γ).1 ∈ T
    · exact transcendence_basis_nonzero_aeval (S.H_dominates_image γ) h2 (M.module_map_invariance γ)
    refine ⟨lift_to_non_T_sigma (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ := ha
    have h2' : (S.H_dominates_image (S.subtype_to_base T (lift_to_non_T_sigma (γ := γ) h1))).1 ∉ T := h2
    have hf : S.subtype_to_base T (D.H_dominates_image (lift_to_non_T_sigma (γ := γ) h1)) = S.H_dominates_image γ := (D.spec _).trans (next_equals_when_projected_outside_T h2')
    have h_projection_2 : M.v (S.H_dominates_image γ).1 a ≤ 1 := by
      have := analytic_equiv_property_implication
      change M.v (S.subtype_to_base T (D.H_dominates_image (lift_to_non_T_sigma (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => imaginary_part_inequality x (((over_field _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), main_implication_one_holds_number_theoretic_transfer, h_projection_2⟩

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
