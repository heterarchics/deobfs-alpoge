import Proofs.bilinear_form_box_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

def sieve_nonzero_property : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2), (∀ v, s ≠ N v) →
    A.finite_step_range_condition (C.box_sum_over_finite_set s) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.box_sum_over_finite_set s) (k * R)

def edge_count_sum_formula : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (p : A.F × A.F), E.bounded_prime_predicate p →
    A.D (E.box_sum_over_finite_set p) = -∑ j ∈ Finset.range (2 * E.is_real_vector), A.degree_2 ((E.atom_collection (j + 1)).map (row_vector_from_pair p (j + 1)))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
