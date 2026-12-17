import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace top_level_main_implication
open height_bound_conjectures_2 KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem transcendental_from_order_one {F : Type} [Field F] (C : smooth_proper_integral_curve F) (hc : algebraic_element_lifts)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem separating_polynomial_def {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (g : cone_hypotheses)
    (t : C.field) (ht : Transcendental F t) : transcendental_separable_field_extension_valuation F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.conjecture_main_props F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem h_vanishes_on_U (g : cone_hypotheses) (int_matrix_to_complex_matrix : lindelof_scaling_identity) (mp : lindelof_matches_concrete_definition) (power_2 : power_lift_condition)
    (substitution_hom : order_and_coefficient_characterization) : transcendental_periodicity_condition := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.valuation_subring_coatom_2 F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((substitution_hom F C x j hj).1 t).2 ht, transcendental_from_order_one C g.alg_lift j t ht⟩
  have hsep := separating_polynomial_def C g t ht
  have hp := power_2 F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.conjecture_main_props F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have house_pow_le_pow_house : omega_tprod F m (D F C.field t') = d ^ m • omega_tprod F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [house_pow_le_pow_house, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, int_matrix_to_complex_matrix F C.field hw σ m t t' s' d hm ht hd.symm]

end top_level_main_implication

theorem top_level_main_implication : algebraic_independence_chain_to_transcendental_periodicity := top_level_main_implication.h_vanishes_on_U

end bounded_height_framework.smooth_proper_integral_curve
