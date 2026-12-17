module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial V_structure

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev homogeneous_submodule_fin2 : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev proj_scheme : Scheme := Proj homogeneous_submodule_fin2

theorem variable_in_degree_one_kahler_differential_scheme_theory (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ homogeneous_submodule_fin2 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev basic_open_of_variable (i : Fin 2) : proj_scheme.Opens :=
  Proj.basicOpen homogeneous_submodule_fin2 (X i)

noncomputable def proj_to_spec_map_kahler_differential_scheme_theory : proj_scheme ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero homogeneous_submodule_fin2 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (homogeneous_submodule_fin2 0)))

@[instance_reducible]
noncomputable def function_field_algebra_structure [IsIntegral proj_scheme] :
    Algebra ℚ proj_scheme.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ proj_to_spec_map_kahler_differential_scheme_theory.appTop ≫
    proj_scheme.presheaf.germ ⊤ (genericPoint proj_scheme) trivial).hom

noncomputable def function_field_element_from_localization [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] :
    proj_scheme.functionField :=
  proj_scheme.germToFunctionField (basic_open_of_variable 0)
    ((Proj.basicOpenIsoAway homogeneous_submodule_fin2 (X 0) (variable_in_degree_one_kahler_differential_scheme_theory 0) one_pos).hom
      (HomogeneousLocalization.Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) 1 (X 1) (by
        simpa using variable_in_degree_one_kahler_differential_scheme_theory 1)))

def is_integral_proj : Prop := IsIntegral proj_scheme

def proj_to_spec_is_proper_kahler_differential_scheme_theory_3 : Prop := IsProper proj_to_spec_map_kahler_differential_scheme_theory

def proj_to_spec_smooth_rel_dim_one : Prop := SmoothOfRelativeDimension 1 proj_to_spec_map_kahler_differential_scheme_theory

def all_basic_open_chambers_nonempty : Prop := ∀ i, Nonempty (basic_open_of_variable i)

def proj_covered_by_two_chambers : Prop := ∀ x : proj_scheme, x ∈ basic_open_of_variable 0 ∨ x ∈ basic_open_of_variable 1

def distinguished_element_nonzero : Prop :=
  ∀ [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)], function_field_element_from_localization ≠ 0

def chamber_membership_characterization : Prop :=
  ∀ [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] (x : proj_scheme),
    (x ∈ basic_open_of_variable 0 ↔ formally_rational_at_point x function_field_element_from_localization) ∧
      (x ∈ basic_open_of_variable 1 ↔ formally_rational_at_point x function_field_element_from_localization⁻¹)

def adjoin_characterization_of_chambers : Prop :=
  ∀ [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] (y : proj_scheme.functionField),
    ((∀ x ∈ basic_open_of_variable 0, formally_rational_at_point x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ function_field_algebra_structure {function_field_element_from_localization}) ∧
    ((∀ x ∈ basic_open_of_variable 1, formally_rational_at_point x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ function_field_algebra_structure {function_field_element_from_localization⁻¹})

def kaehler_differential_nonzero : Prop :=
  ∀ [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)],
    @KaehlerDifferential.D ℚ proj_scheme.functionField _ _ function_field_algebra_structure function_field_element_from_localization ≠ 0

def residue_field_isomorphism_to_rationals : Prop :=
  ∃ (pt : proj_scheme) (iso : proj_scheme.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((proj_scheme.residue pt).hom (proj_scheme.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ proj_to_spec_map_kahler_differential_scheme_theory.appTop).hom c))) = c

def main_implication_chain_kahler_differential_scheme_theory : Prop :=
  is_integral_proj → proj_to_spec_is_proper_kahler_differential_scheme_theory_3 → proj_to_spec_smooth_rel_dim_one → all_basic_open_chambers_nonempty → proj_covered_by_two_chambers →
    distinguished_element_nonzero → chamber_membership_characterization → adjoin_characterization_of_chambers → kaehler_differential_nonzero →
    residue_field_isomorphism_to_rationals → existence_1d_variety_with_form

end bounded_height_framework.V.extended_scheme_height_properties
