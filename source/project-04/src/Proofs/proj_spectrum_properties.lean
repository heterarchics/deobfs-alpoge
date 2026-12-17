module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem irrelevant_ideal_not_bot :
    ¬HomogeneousIdeal.irrelevant homogeneous_submodule_fin2 ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant homogeneous_submodule_fin2 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal homogeneous_submodule_fin2).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def projective_spectrum_point : ProjectiveSpectrum homogeneous_submodule_fin2 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := irrelevant_ideal_not_bot

private theorem singleton_dense_in_projective_spectrum :
    closure ({projective_spectrum_point} : Set (ProjectiveSpectrum homogeneous_submodule_fin2)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem irreducible_space_instance : IrreducibleSpace proj_scheme := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := projective_spectrum_point)).closure
  rw [singleton_dense_in_projective_spectrum] at h
  exact h

private theorem stalk_is_reduced (x : proj_scheme) :
    _root_.IsReduced (proj_scheme.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime homogeneous_submodule_fin2 x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso homogeneous_submodule_fin2 x).hom.hom
    (Proj.stalkIso homogeneous_submodule_fin2 x).commRingCatIsoToRingEquiv.injective

theorem proj_bivariate_polynomials_integral : is_integral_proj := by
  have := irreducible_space_instance
  have : AlgebraicGeometry.IsReduced proj_scheme :=
    @isReduced_of_isReduced_stalk _ stalk_is_reduced
  exact isIntegral_of_irreducibleSpace_of_isReduced proj_scheme

end bounded_height_framework.V.extended_scheme_height_properties
