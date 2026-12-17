module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private instance away_nontrivial (i : Fin 2) :
    Nontrivial (HomogeneousLocalization.Away homogeneous_submodule_fin2 (X i)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h'
  have hX : (X i : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero i
  have hinj := IsLocalization.injective (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  exact zero_ne_one (hinj (by rw [map_zero, map_one]; exact h'))

theorem all_chambers_nonempty : all_basic_open_chambers_nonempty := by
  intro i
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away homogeneous_submodule_fin2 (X i)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have hp : Proj.awayι homogeneous_submodule_fin2 (X i) (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos p ∈
      (Proj.awayι homogeneous_submodule_fin2 (X i) (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos).opensRange := ⟨p, rfl⟩
  rw [Proj.opensRange_awayι] at hp
  exact ⟨⟨_, hp⟩⟩

end bounded_height_framework.V.extended_scheme_height_properties
