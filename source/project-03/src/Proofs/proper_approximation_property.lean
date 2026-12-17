module
public import Proofs.germ_spec_neron_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open CategoryTheory AlgebraicGeometry

private lemma from_spec_stalk_naturality {L : Type} [Field L] (A : geometrically_integral_proper_over_spec L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.functionField_abelian_scheme_morphisms)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.functionField_abelian_scheme_morphisms)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem proper_approximation_property_smooth_frame_approximation_height_bounds_2 : proper_approximation_property_smooth_frame_approximation_height_bounds_3 := by
  intro L R _ _ _ _ _ _ _ _ A 𝒩 hP O hO
  have hV : ValuativeCriterion.Existence 𝒩.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) 𝒩.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : R →+* O := ((algebraMap L A.functionField_abelian_scheme_morphisms).comp (algebraMap R L)).codRestrict O hO
  let Q : ValuativeCommSq 𝒩.hom :=
    { R := O, K := A.functionField_abelian_scheme_morphisms, i₁ := A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.build_monic_poly,
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, from_spec_stalk_naturality]
        simp only [← Spec.map_comp]
        rfl⟩ }
  obtain ⟨l⟩ := (hV Q).exists_lift
  obtain ⟨z, hz⟩ := neron_model_factorization.local_ring_factorization_through_neron_model_holds L R A 𝒩 O O.subtype l.l l.fac_left
  exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
