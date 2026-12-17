module
public import Proofs.p_adic_lattice_points
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

private theorem is_galois_extension_polynomial_coefficient_valuation_bounds : IsGalois ℚ hypothesis_bundle_discriminant_height_main :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ hypothesis_bundle_discriminant_height_main, IsAlgClosure.normal ℚ hypothesis_bundle_discriminant_height_main⟩

theorem galois_fixed_element_membership : galois_fixed_implies_in_field := by
  intro L x hx
  have := is_galois_extension_polynomial_coefficient_valuation_bounds
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
