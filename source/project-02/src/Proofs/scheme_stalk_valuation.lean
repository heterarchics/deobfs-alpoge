import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



section
open CategoryTheory AlgebraicGeometry

theorem identity_morphism_stalk_map (R : CommRingCat.{0}) [IsLocalRing R] (g : Spec R ⟶ Spec R)
    (hg : g = 𝟙 _) :
    (Spec R).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R)) trivial ≫
      Scheme.stalkClosedPointTo g = (Scheme.ΓSpecIso R).hom := by
  rw [← Spec.map_id] at hg
  subst hg
  rw [Scheme.germ_stalkClosedPointTo_Spec, Category.comp_id]

theorem germ_to_function_field_compatible (X : Scheme.{0}) [IsIntegral X] (y : X) (s : Γ(X, ⊤)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial s) =
      X.presheaf.germ ⊤ (genericPoint X) trivial s :=
  congrArg (fun φ => φ.hom s)
    (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial ((genericPoint_spec X).specializes trivial))

theorem valuation_of_algebra_map_scheme_function_field_main_construction {F : Type} [Field F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) (a : F) :
    stalk_eval_at_point x.1 (algebraMap F C.field a) a := by
  refine ⟨C.X.presheaf.germ ⊤ x.sequence_term trivial (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)),
    (germ_to_function_field_compatible C.X _ _).trans rfl, ?_⟩
  have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of F)).inv a))
    (identity_morphism_stalk_map (.of F) (x.1 ≫ C.hom) x.2)
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo x.1).hom
    ((Scheme.ΓSpecIso (.of F)).inv a)) (C.hom.germ_stalkMap ⊤ x.sequence_term trivial)
  simp only [Scheme.stalkClosedPointTo_comp] at h1 h3
  exact (h3.symm.trans h1).trans (by simp)

theorem structure_map_factors_through_spec {F : Type} [Field F] (C : smooth_proper_integral_curve F) :
    generic_point_to_integral_scheme C.X ≫ C.hom = spec (algebraMap F C.field) := by
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of F)).hom), Category.assoc,
    SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality C.hom, generic_point_to_integral_scheme,
    Scheme.fromSpecStalk_toSpecΓ_assoc, spec, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp,
    show CommRingCat.ofHom (algebraMap F C.field) = (Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ trivial from rfl, Iso.hom_inv_id_assoc]

end


theorem prop_three_hypotheses_implication_holds : three_hypotheses_to_curve_over_field := by
  intro _ hU hV F _ C
  have hc : ∀ a z, algebraMap F C.field a ∈ stalk_image_subring z := fun a z =>
    ((hU C.X).2.2 ⊤ trivial
      (C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv a)) z trivial).1
  refine ⟨structure_map_factors_through_spec C, hc, fun x f a => ?_⟩
  obtain ⟨φ, hφ, h_lift_vanishing⟩ := (hV C.X F x.1).1
  have hca : φ ⟨_, hc a (derivative_region x.1)⟩ = a := by
    obtain ⟨_, e⟩ := (hφ _ a).1 (valuation_of_algebra_map_scheme_function_field_main_construction C x a)
    exact e
  have h_homogeneous_in_set : ∀ g, integral_element_at_point x.sequence_term g ↔ ∃ h : g ∈ stalk_image_subring (derivative_region x.1), φ ⟨g, h⟩ = 0 := by
    intro g
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hg : algebraMap _ C.field b ∈ stalk_image_subring (derivative_region x.1) := ⟨b, rfl⟩
      refine ⟨hg, not_not.1 fun kernel_nonzero => ?_⟩
      exact ((hU C.X).1 _ |>.2.2 _ hg).1 ((h_lift_vanishing ⟨_, hg⟩).1 kernel_nonzero) ⟨b, hb, rfl⟩
    · rintro ⟨hg, e⟩
      by_contra hn
      exact ((h_lift_vanishing ⟨g, hg⟩).2 (((hU C.X).1 g).2.2 _ hg |>.2 hn)) e
  rw [hφ, h_homogeneous_in_set]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨sub_mem h (hc a _), ?_⟩
    have : (⟨f - algebraMap F C.field a, sub_mem h (hc a _)⟩ : stalk_image_subring (derivative_region x.1)) =
      ⟨f, h⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, e, hca, sub_self]
  · rintro ⟨h, e⟩
    have hf : f ∈ stalk_image_subring (derivative_region x.1) := by simpa using add_mem h (hc a (derivative_region x.1))
    refine ⟨hf, ?_⟩
    have : (⟨f - algebraMap F C.field a, h⟩ : stalk_image_subring (derivative_region x.1)) =
      ⟨f, hf⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, hca, sub_eq_zero] at e
    exact e

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
