module
public import Proofs.stalk_map_injectivity_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry

public theorem main_theorem_essentially_finite_and_formally_smooth : essentially_finite_and_formally_smooth := by
  intro L R _ _ _ A 𝒩 z
  have : Smooth 𝒩.hom := 𝒩.smooth
  let p : PrimeSpectrum R := 𝒩.hom z
  letI := stalk_algebra_instance 𝒩 z
  letI : Algebra ((Spec (.of R)).presheaf.stalk p) (𝒩.left.presheaf.stalk z) :=
    (𝒩.hom.stalkMap z).hom.toAlgebra
  letI : Algebra R ((Spec (.of R)).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  haveI : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  haveI : IsScalarTower R ((Spec (.of R)).presheaf.stalk p) (𝒩.left.presheaf.stalk z) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change (𝒩.left.presheaf.germ ⊤ z trivial).hom (𝒩.hom.appTop ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
      (𝒩.hom.stalkMap z).hom ((Spec (.of R)).presheaf.germ ⊤ p trivial ((Scheme.ΓSpecIso (.of R)).inv.hom r))
    exact (Scheme.Hom.germ_stalkMap_apply 𝒩.hom ⊤ z trivial _).symm
  haveI : Algebra.EssFiniteType ((Spec (.of R)).presheaf.stalk p) (𝒩.left.presheaf.stalk z) :=
    LocallyOfFiniteType.stalkMap 𝒩.hom z
  haveI : Algebra.FormallySmooth ((Spec (.of R)).presheaf.stalk p) (𝒩.left.presheaf.stalk z) :=
    Scheme.Hom.mem_smoothLocus.mp (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)
  haveI : Algebra.EssFiniteType R ((Spec (.of R)).presheaf.stalk p) := .of_isLocalization _ p.asIdeal.primeCompl
  haveI : Algebra.FormallySmooth R ((Spec (.of R)).presheaf.stalk p) := .of_isLocalization p.asIdeal.primeCompl
  exact ⟨.comp R ((Spec (.of R)).presheaf.stalk p) _, .comp R ((Spec (.of R)).presheaf.stalk p) _⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
