module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma away_mk_ne_zero :
    HomogeneousLocalization.Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) 1 (X 1)
      (by simpa using variable_in_degree_one_kahler_differential_scheme_theory 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem distinguished_element_nonzero_main_result : distinguished_element_nonzero := by
  intro _ _ h
  apply away_mk_ne_zero
  unfold function_field_element_from_localization at h
  have h1 := ((Scheme.germToFunctionField_injective proj_scheme (basic_open_of_variable 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway homogeneous_submodule_fin2 (X 0) (variable_in_degree_one_kahler_differential_scheme_theory 0) one_pos).inv.hom h1
  simpa using h2

end bounded_height_framework.V.extended_scheme_height_properties
