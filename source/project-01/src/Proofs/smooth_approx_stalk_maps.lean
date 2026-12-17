module
public import Proofs.stalk_map_injectivity_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry

public theorem is_smooth_approximation_stalk_maps : stalk_map_compatibility := by
  intro L R _ _ _ A 𝒩 z h r
  have key : 𝒩.left.presheaf.germ ⊤ (generic_point_specialization 𝒩) trivial ≫ 𝒩.build_monic_poly.stalkMap (genericPoint _) =
      𝒩.build_monic_poly.appTop ≫ A.toOver.left.germToFunctionField ⊤ :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have e : ring_to_stalk_map 𝒩 z ≫ stalk_map_from_specialization 𝒩 h = CommRingCat.ofHom (algebraMap R L) ≫
      (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← 𝒩.isPullback.w,
      Scheme.Hom.comp_appTop_assoc, ring_to_stalk_map, stalk_map_from_specialization, Category.assoc, Category.assoc]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [key]
  exact congrArg (fun f => f.hom r) e

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
