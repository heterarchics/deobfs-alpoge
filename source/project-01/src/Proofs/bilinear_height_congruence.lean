import Proofs.bilinear_form_height_correction

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem bilinear_form_implies_height_correction_congruence : matrix_map_sub_height_kernel → height_correction_congruence_invariance := by
  intro congr A ι κ _ _ t t' S h
  have h_measure_bound_2 : A.B.moment_matrix t S = A.B.moment_matrix t' S := by
    unfold structure_tate_data.moment_matrix
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold height_correction_term_height_correction_bilinear_congruence
  rw [asymptotic_growth_condition.ker_of_equal_morphisms h, asymptotic_growth_condition.map_congr_on_submodule h, h_measure_bound_2]

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
