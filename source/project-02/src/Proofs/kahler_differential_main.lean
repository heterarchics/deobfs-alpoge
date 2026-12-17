module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma algebraMap_rat_bijective :
    Function.Bijective (algebraMap ℚ (homogeneous_submodule_fin2 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem main_theorem_kahler_differential_scheme_theory : proj_to_spec_is_proper_kahler_differential_scheme_theory_3 := by
  have : Algebra.FiniteType (homogeneous_submodule_fin2 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (homogeneous_submodule_fin2 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 algebraMap_rat_bijective
  unfold proj_to_spec_is_proper_kahler_differential_scheme_theory_3 proj_to_spec_map_kahler_differential_scheme_theory
  infer_instance

end bounded_height_framework.V.extended_scheme_height_properties
