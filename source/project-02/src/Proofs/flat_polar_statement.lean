import Proofs.graded_module_count_bounds
import Proofs.ghost_weight_stratification

noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework
open bounded_height_framework.height_bound_framework.polynomial_data_structure (weight_of_element)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

open main_polar_statement in
theorem flat_one_polar_statement_holds : main_polar_statement := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (weight_of_element p (const_fin_fun 2 (m + 1)))),
      weightedHomogeneousComponent (weight_of_element p (const_fin_fun 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (weight_of_element p (const_fin_fun 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_contradiction_3
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N h_contradiction_3)
  rw [← hsum, compatible_extension, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => weighted_homogeneous_evaluation_flat_one_witt_vector_evaluation hr f hk _ N (polynomial_data_structure.weighted_homogeneous_component_preservation_holds _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end bounded_height_framework.Flat.One
