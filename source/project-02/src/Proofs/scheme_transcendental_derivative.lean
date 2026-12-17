import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem scheme_main_result_scheme_theoretic_main_4 : scheme_prop_c_scheme_to_transcendental_derivative := by
  intro extended_scheme_structure_instance E _ _ C m t t' hm ht ht'
  have hf : purely_transcendental E C.field := (extended_scheme_structure_instance.feasible_set_def E C).1
  have hsep := extended_scheme_structure_instance.separating_polynomial_def E C.field hf.1
  have h_transcendental_frobenius : ∀ u : C.field, Transcendental E u → transcendental_separable_field_extension_valuation E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (h_transcendental_frobenius t' ht')).2 (D E C.field t)
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    have height_zero_one_bound := (hsep.2.2 t (h_transcendental_frobenius t ht)).1
    have : (1 : C.field) = 0 := height_zero_one_bound (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have house_pow_le_pow_house : omega_tprod E m (D E C.field t) = d ^ m • omega_tprod E m (D E C.field t') := by
    have h2 := ((extended_scheme_structure_instance.powers E C.field hf.1) t' m (h_transcendental_frobenius t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [omega_tprod, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ moller_character_formula, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [house_pow_le_pow_house, mul_smul]
  · rw [extended_scheme_structure_instance.lindelof_match E C σ m s t]
    exact extended_scheme_structure_instance.lindelof_scaling E C.field hf σ m t' t s d hm ht' hd.symm

end bounded_height_framework.scheme_height_bounds.Scheme
