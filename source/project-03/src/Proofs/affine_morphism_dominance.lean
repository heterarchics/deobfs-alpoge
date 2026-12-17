module
public import Proofs.stalk_map_injectivity_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L} (𝒩 : smooth_model_structure A R)

theorem germ_compatibility_under_morphism {z : 𝒩.left} (h : generic_point_specialization 𝒩 ⤳ z) (U : 𝒩.left.Opens) (hz : z ∈ U)
    (s : Γ(𝒩.left, U)) :
    (stalk_map_from_specialization 𝒩 h).hom (𝒩.left.presheaf.germ U z hz s) =
      A.toOver.left.presheaf.germ (𝒩.build_monic_poly ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz)
        (𝒩.build_monic_poly.app U s) := by
  have e : 𝒩.left.presheaf.germ U z hz ≫ stalk_map_from_specialization 𝒩 h = 𝒩.build_monic_poly.app U ≫
      A.toOver.left.presheaf.germ (𝒩.build_monic_poly ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz) := by
    rw [stalk_map_from_specialization]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  exact congrArg (fun f => f.hom s) e

theorem is_affine_homomorphism : IsAffineHom 𝒩.build_monic_poly :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) 𝒩.isPullback.flip
    inferInstance

theorem scheme_theoretically_dominant [IsDomain R] (hr_applied : Function.Injective (algebraMap R L)) :
    IsSchemeTheoreticallyDominant 𝒩.build_monic_poly := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
    rw [isDominant_iff]
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun p => ?_)
    have hb : Spec.map (CommRingCat.ofHom (algebraMap R L)) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ hr_applied)
    have hmem : (⊥ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
      ⟨_, hb⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  haveI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    .of_isDominant _
  exact .of_isPullback 𝒩.isPullback.flip

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
