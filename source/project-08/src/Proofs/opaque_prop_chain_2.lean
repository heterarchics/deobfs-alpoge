import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem opaque_prop_n_holds : prop_n_field_extension_valuation := by
  intro _ h_last_2 algebraic_input h_one_le_prod h_product_bound_5 M Γ Γ'
  by_contra kernel_nonzero
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := h_one_le_prod M Γ t ht
  obtain ⟨Z'⟩ := h_one_le_prod M Γ' t ht
  have h1 := (h_product_bound_5 M Γ t Z ht).1
  have h2 := (h_product_bound_5 M Γ' t Z' ht).1
  let f_filtration : (Z.S ⊕ Z'.S) → matrix_filtration_data M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let quasi_parallelogram_law : ∀ i, ValuationSubring (f_filtration i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (f_filtration i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let fin_measurable : ∀ i, (f_filtration i).V := fun i =>
    Sum.rec (motive := fun i => (f_filtration i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have germ_eq_f : ∀ i, good_chart_condition (f_filtration i) (quasi_parallelogram_law i) (Af i) ∧ pole_order_condition t (Af i) (fin_measurable i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((h_last_2 M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) kernel_nonzero
    · exact absurd ((h_last_2 M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm kernel_nonzero
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := algebraic_input M (Z.S ⊕ Z'.S) f_filtration quasi_parallelogram_law Af t (fun i => (germ_eq_f i).1) hinj ht fin_measurable
    (fun i => (germ_eq_f i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation (quasi_parallelogram_law (Sum.inl q)) ((f_filtration (Sum.inl q)).ρ (fin_measurable (Sum.inl q))))
      = ∑ Q ∈ Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation (quasi_parallelogram_law (Sum.inr q)) ((f_filtration (Sum.inr q)).ρ (fin_measurable (Sum.inr q))))
      = ∑ Q ∈ Z'.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end bounded_height_framework.smooth_proper_integral_curve
