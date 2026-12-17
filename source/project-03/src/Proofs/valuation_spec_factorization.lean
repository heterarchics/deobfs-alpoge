module
public import Proofs.neron_model_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
open CategoryTheory AlgebraicGeometry

private lemma from_spec_stalk_naturality {L : Type} [Field L] (A : geometrically_integral_proper_over_spec L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.functionField_abelian_scheme_morphisms)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.functionField_abelian_scheme_morphisms)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem valuation_subring_spec_map_exists_neron_model_factorization_3 : valuation_subring_spec_map_exists_neron_model_factorization_2 := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.functionField_abelian_scheme_morphisms).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.functionField_abelian_scheme_morphisms, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [from_spec_stalk_naturality, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
