module
public import Proofs.affine_morphism_dominance

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry

public theorem stalk_map_injectivity_public : injectivity_of_stalk_map := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := is_affine_homomorphism 𝒩
  haveI := scheme_theoretically_dominant 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.build_monic_poly ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [germ_compatibility_under_morphism] at ht
  have h1 : 𝒩.build_monic_poly.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.build_monic_poly ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.build_monic_poly U (h1.trans (map_zero _).symm), map_zero]

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
