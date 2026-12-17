module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def two_var_rational_function_field : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field two_var_rational_function_field :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero two_var_rational_function_field :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ two_var_rational_function_field), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem kaehler_differential_X1_over_X0_nonzero :
    KaehlerDifferential.D ℚ two_var_rational_function_field
      (algebraMap (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := two_var_rational_function_field
  let b := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ S L).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ L (algebraMap S L (X i)) := fun i => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact X_ne_zero 0
  intro hD
  have h1 : algebraMap S L (X 1) =
      (algebraMap S L (X 1) / algebraMap S L (X 0)) * algebraMap S L (X 0) :=
    (div_mul_cancel₀ _ h0).symm
  have key : b 1 = (algebraMap S L (X 1) / algebraMap S L (X 0)) • b 0 := by
    rw [hb 1, hb 0, h1, Derivation.leibniz, ← h1, hD, smul_zero, add_zero]
  have := congr_arg (fun v => b.repr v 1) key
  simp at this

private theorem injective_ring_hom_sends_X1_over_X0 :
    ∃ ψ : HomogeneousLocalization.Away homogeneous_submodule_fin2 (X 0) →+* two_var_rational_function_field,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) 1 (X 1)
          (by simpa using variable_in_degree_one_kahler_differential_scheme_theory 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := two_var_rational_function_field
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact X_ne_zero 0
  have hunit : ∀ s : Submonoid.powers (X 0 : S), IsUnit (algebraMap S L s) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ h0
  let φ : Localization.Away (X 0 : S) →+* L :=
    IsLocalization.lift (S := Localization.Away (X 0 : S)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (X 0 : S))
      (S := Localization.Away (X 0 : S)) (hg := hunit)).mpr fun x y => ?_
    constructor
    · intro h
      rw [← IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit x, h,
        IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit y]
    · intro h
      rw [hinj h]
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away homogeneous_submodule_fin2 (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem integral_extension_ring_hom_to_localization [IsIntegral proj_scheme]
    [Nonempty (basic_open_of_variable 0)] :
    ∃ ι : proj_scheme.functionField →+* two_var_rational_function_field,
      ι function_field_element_from_localization =
        algebraMap (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) two_var_rational_function_field (X 0) := by
  obtain ⟨ψ, hψ, h_tendsto⟩ := injective_ring_hom_sends_X1_over_X0
  have hU : IsAffineOpen (basic_open_of_variable 0) :=
    Proj.isAffineOpen_basicOpen homogeneous_submodule_fin2 (X 0) (variable_in_degree_one_kahler_differential_scheme_theory 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen proj_scheme (basic_open_of_variable 0) hU
  let e := (Proj.basicOpenIsoAway homogeneous_submodule_fin2 (X 0) (variable_in_degree_one_kahler_differential_scheme_theory 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(proj_scheme, basic_open_of_variable 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← h_tendsto]
  change IsFractionRing.lift _ (algebraMap Γ(proj_scheme, basic_open_of_variable 0)
    proj_scheme.functionField (e (HomogeneousLocalization.Away.mk homogeneous_submodule_fin2
      (variable_in_degree_one_kahler_differential_scheme_theory 0) 1 (X 1) (by simpa using variable_in_degree_one_kahler_differential_scheme_theory 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem kaehler_differential_nonzero_instance : kaehler_differential_nonzero := by
  intro _ _
  let := function_field_algebra_structure
  obtain ⟨ι, hι⟩ := integral_extension_ring_hom_to_localization
  let : Algebra proj_scheme.functionField two_var_rational_function_field := ι.toAlgebra
  have : IsScalarTower ℚ proj_scheme.functionField two_var_rational_function_field :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap proj_scheme.functionField two_var_rational_function_field).comp
        (algebraMap ℚ proj_scheme.functionField))) q
  intro hD
  apply kaehler_differential_X1_over_X0_nonzero
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ proj_scheme.functionField two_var_rational_function_field
    function_field_element_from_localization
  rw [hD, map_zero] at this
  exact this.symm

end bounded_height_framework.V.extended_scheme_height_properties
