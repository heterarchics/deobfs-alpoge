module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L} (𝒩 : smooth_model_structure A R)

def generic_point_specialization : 𝒩.left := 𝒩.build_monic_poly (genericPoint A.toOver.left)

def stalk_map_from_specialization {z : 𝒩.left} (h : generic_point_specialization 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.build_monic_poly.stalkMap (genericPoint A.toOver.left)

def ring_to_stalk_map (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev stalk_algebra_instance (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (ring_to_stalk_map 𝒩 z).hom.toAlgebra

def injectivity_of_stalk_map : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : geometrically_integral_proper_over_spec L) (𝒩 : smooth_model_structure A R) (z : 𝒩.left) (h : generic_point_specialization 𝒩 ⤳ z),
      Function.Injective (stalk_map_from_specialization 𝒩 h).hom

def germ_units : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : geometrically_integral_proper_over_spec L) (𝒩 : smooth_model_structure A R) (z : 𝒩.left) (h : generic_point_specialization 𝒩 ⤳ z)
    (x : A.functionField_abelian_scheme_morphisms), ∃ a b : 𝒩.left.presheaf.stalk z,
      (stalk_map_from_specialization 𝒩 h).hom b ≠ 0 ∧ x * (stalk_map_from_specialization 𝒩 h).hom b = (stalk_map_from_specialization 𝒩 h).hom a

def essentially_finite_and_formally_smooth : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : geometrically_integral_proper_over_spec L) (𝒩 : smooth_model_structure A R)
    (z : 𝒩.left), letI := stalk_algebra_instance 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def stalk_map_compatibility : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : geometrically_integral_proper_over_spec L) (𝒩 : smooth_model_structure A R)
    (z : 𝒩.left) (h : generic_point_specialization 𝒩 ⤳ z) (r : R),
      (stalk_map_from_specialization 𝒩 h).hom ((ring_to_stalk_map 𝒩 z).hom r) = algebraMap L A.functionField_abelian_scheme_morphisms (algebraMap R L r)

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
