import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S} {f : F}

theorem solve_linear_equation {D E l : L} (h : D ≠ 0 ∨ E ≠ 0) (h0 : D + l * E = 0) :
    l = -D / E := by
  rcases eq_or_ne E 0 with hE | hE
  · subst hE
    simp only [mul_zero, add_zero] at h0
    exact absurd h0 (h.resolve_right (by simp))
  · field_simp
    linear_combination h0

theorem separating_element_existence_valuation_residue_field_approximation (hb : rank_one_valuation_extension L b) (hK : V.good_element_axioms b f) (P : Finset (S.dependent_pair_type × S.dependent_pair_type))
    (hP : ∀ p ∈ P, V.is_wth_power_form f p.1 ∧ V.is_wth_power_form f p.2 ∧ ∃ a ∈ V.A Ω f, V.ev p.1 a ≠ V.ev p.2 a) :
    ∃ g ∈ V.A Ω f, ∀ p ∈ P, V.ev p.1 g ≠ V.ev p.2 g := by
  have : CharZero L := hb.char
  obtain ⟨R, hR⟩ := hK.ring
  have hA : ∀ a, a ∈ V.A Ω f ↔ a ∈ R := fun a => by rw [← hR]; rfl
  induction P using Finset.induction_on with
  | empty => exact ⟨0, (hA 0).2 R.zero_mem, by simp⟩
  | insert q P hq ih =>
    obtain ⟨g, hg, integer_primitive⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨-, -, a, ha, hqa⟩ := hP q (Finset.mem_insert_self q P)
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ((insert q P).image fun p =>
      -(V.ev p.1 g - V.ev p.2 g) / (V.ev p.1 a - V.ev p.2 a))
    have hc : card_le_pow_self Ω l ∈ V.A Ω f := hK.const _ (hb.sum_log_terms_bounded l)
    have hla : card_le_pow_self Ω l * a ∈ V.A Ω f := (hA _).2 (R.mul_mem ((hA _).1 hc) ((hA _).1 ha))
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ β, V.is_wth_power_form f β → V.ev β (g + card_le_pow_self Ω l * a) = V.ev β g + l * V.ev β a := by
      intro β hβ
      rw [hK.ev_add_tree_pullback_submodule β hβ g hg _ hla, hK.val_X_multiplicative β hβ _ hc a ha, hK.ev_algebraMap_eq_id β _ l (by simp)]
    refine ⟨g + card_le_pow_self Ω l * a, (hA _).2 (R.add_mem ((hA _).1 hg) ((hA _).1 hla)), fun p hp => ?_⟩
    obtain ⟨hp1, hp2, -⟩ := hP p hp
    rw [homogeneous_form_eval_diophantine_approximation_main_2 _ hp1, homogeneous_form_eval_diophantine_approximation_main_2 _ hp2]
    intro h
    have hDE : V.ev p.1 g - V.ev p.2 g ≠ 0 ∨ V.ev p.1 a - V.ev p.2 a ≠ 0 := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Or.inr (sub_ne_zero.2 hqa)
      · exact Or.inl (sub_ne_zero.2 (integer_primitive p hp))
    exact hl (Finset.mem_image.2
      ⟨p, hp, (solve_linear_equation hDE (by linear_combination h)).symm⟩)

theorem differential_operator_separation_chain : prop_separation := by
  intro orbit_separation L Ω F _ _ _ _ _ _ b S V hb hV f B hf hB
  have hK := orbit_separation L Ω F b S V hb hV f hf
  obtain ⟨g, hg, hsep⟩ := separating_element_existence_valuation_residue_field_approximation hb hK
    ((B ×ˢ B).filter fun p => ¬V.affine_line_cover_data Ω f p.1 p.2) (by
      intro p hp
      obtain ⟨hp, hng⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      refine ⟨hB _ h1, hB _ h2, ?_⟩
      by_contra h
      exact hng ⟨hB _ h1, hB _ h2, fun a ha => by_contra fun kernel_nonzero => h ⟨a, ha, kernel_nonzero⟩⟩)
  refine ⟨g, hg, fun β hβ β' hβ' h => ?_⟩
  by_contra hng
  exact hsep (β, β') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hβ, hβ'⟩, hng⟩) h

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
