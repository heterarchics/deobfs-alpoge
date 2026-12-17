import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_nonvanishing_criterion

theorem valuation_lt_one_iff_nonvanishing (b : extended_structure_field_extension_valuation) (frame_derivative_formula : vanishing_at_points) {F : Type} [Field F] (C : smooth_proper_integral_curve F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, integral_element_at_point y f) ↔ ∀ Q ∈ existence_valuation_subring_bundle Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.valuation_local_props F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((frame_derivative_formula F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((frame_derivative_formula F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end valuation_nonvanishing_criterion

theorem valuation_nonvanishing_criterion : implies_multi_hypothesis_f := by
  intro b h_extra_83 h_intro_42 h_theta_diff_2 h_intro_7 frame_derivative_formula h_weight_2 h_intro_80 F _ _ P w O hO
  obtain ⟨h_le_hi, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have h_subset_2 : ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ existence_valuation_subring_bundle (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a bilinear_form_add_left_pointwise_product_bilinear_shift
      rw [hI f a bilinear_form_add_left_pointwise_product_bilinear_shift]
      exact valuation_nonvanishing_criterion.valuation_lt_one_iff_nonvanishing b frame_derivative_formula P.C _ f
    constructor
    · intro hG
      exact h_extra_83 F P.C.field P.C.genus_2 w O j hO hgen hj.1 _ I h_subset_2 (h_weight_2 F P w O j hO hj hG)
    · intro hD
      exact h_intro_80 F P w O j hO hj (h_intro_42 F P.C.field P.C.genus_2 w O j hO hgen hj.1 hg _ I h_subset_2 hD)
  · obtain ⟨hu, h_tendsto_sum, h_nat_degree_bound_3, gauss_valuation_on_polynomials⟩ := hP
    obtain ⟨j, hj⟩ := (b.valuation_subring_coatom_2 F P.C).1 P.x
    have add_order_eq_n : (j u).order < 0 := by
      by_contra h
      exact h_tendsto_sum ((hj.2 u).1 (not_lt.1 h))
    have pred_trace : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := h_le_hi.2 u halg
      apply h_tendsto_sum
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : transcendental_growth_condition F P.C.field 0 := ((h_theta_diff_2 F P.C.field).1 u pred_trace hu).1
    have hg0 : P.C.genus_2 = 0 := by
      have e1 := ((b.field_valuation_2 F P.C.field).1 _).1 hgen
      have e2 := ((b.field_valuation_2 F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have h_divides_iff : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ existence_valuation_subring_bundle (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (gauss_valuation_on_polynomials p).trans (valuation_nonvanishing_criterion.valuation_lt_one_iff_nonvanishing b frame_derivative_formula P.C _ _)
    rw [← h_intro_7 F P.C.field P.C.genus_2 w O j hO hgen hj.1 hg0 _ u f hu add_order_eq_n h_nat_degree_bound_3 h_divides_iff]
    exact ⟨h_weight_2 F P w O j hO hj, h_intro_80 F P w O j hO hj⟩

end bounded_height_framework.smooth_proper_integral_curve
