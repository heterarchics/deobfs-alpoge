module
public import Proofs.scheme_transcendence_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Limits TensorProduct

private lemma affine_open_spec_map_factorization {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F)
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom
      (@algebraMap F Γ(A.toOver.left, W) _ _ (A.scheme_global_sections_algebra W))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top _) hW le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem tensor_product_is_domain_alias : tensor_product_is_domain_gaussian_theta_transformations := by
  intro F _ A σ W hW applied
  let := σ.toAlgebra
  let := A.scheme_global_sections_algebra W
  have hint : IsIntegral (pullback A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := A.toOver.hom))
      ℂ _
  let e : Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ)) ≅
      pullback applied.fromSpec (pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    (pullbackSpecIso F Γ(A.toOver.left, W) ℂ).symm ≪≫
      pullback.congrHom (affine_open_spec_map_factorization A applied).symm rfl ≪≫
      (pullbackRightPullbackFstIso _ _ _).symm
  have : IsIntegral (Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ))) :=
    isIntegral_of_isOpenImmersion (e.hom ≫ pullback.snd _ _)
  have hd : IsDomain (Γ(A.toOver.left, W) ⊗[F] ℂ) := (affine_isIntegral_iff _).mp this
  exact (Algebra.TensorProduct.comm F ℂ Γ(A.toOver.left, W)).toMulEquiv.isDomain _

end bounded_height_framework.gaussian_theta_transformations
