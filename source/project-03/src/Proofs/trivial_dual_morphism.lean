module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

def trivial_dual_over_field (L : Type) [Field L] : geometrically_integral_proper_over_spec L where
  toOver := 𝟙_ _
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 (Spec (.of L))))
  integral := ⟨fun K _ y Z fst snd h =>
    have : IsIso snd := h.isIso_snd_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of L)))))
    IsIntegral.of_isIso (inv snd)⟩

def trivial_dual_morphism (L R : Type) [Field L] [CommRing R] [Algebra R L] : smooth_model_structure (trivial_dual_over_field L) R where
  left := Spec (.of R)
  hom := 𝟙 _
  smooth := inferInstance
  separated := inferInstance
  quasi_compact_hyp := inferInstance
  build_monic_poly := Spec.map (CommRingCat.ofHom (algebraMap R L))
  isPullback := IsPullback.id_vert _

theorem good_pair_to_element : full_equivalence_data := fun L R _ _ _ => by
  refine ⟨_, trivial_dual_morphism L R, fun Y Y' y y' j _ h φ hφ => ⟨y, ⟨Category.comp_id _, ?_⟩, fun f hf => ?_⟩,
    inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  · obtain rfl : φ = y' := (Category.comp_id _).symm.trans hφ
    exact h.w
  · exact (Category.comp_id _).symm.trans hf.1

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
