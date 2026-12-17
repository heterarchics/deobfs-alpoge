import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem valuation_divisibility_axioms_holds : alias_valuation_divisibility_axioms := by
  intro K _ _ V
  refine ⟨fun D => integral_element_structure.divisor_equiv_exists D V, fun D u h => ⟨integral_element_structure.divisor_equiv_nonzero h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [integral_element_structure.divisor_equiv_iff_valuation_eq] at *
  · rw [integral_element_structure.divisor_valuation_neg, map_inv₀, h]
  · rw [h]
  · rw [integral_element_structure.S_bound_add_le_shift, integral_element_structure.valuation_sub_div, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [integral_element_structure.valuation_nsmul_divisor, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => integral_element_structure.value_group_pow_injective hn.ne' h⟩
  · rw [integral_element_structure.valuation_of_support_divisor hs]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
