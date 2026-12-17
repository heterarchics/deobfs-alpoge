import Proofs.bilinear_form_height_correction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem bilinear_form_implies_height_correction_congruence : matrix_map_sub_height_kernel → height_correction_congruence_invariance := by
  intro congr A ι κ _ _ t t' S h
  have h_measure_bound_2 : A.B.galois_action_hom t S = A.B.galois_action_hom t' S := by
    unfold structure_tate_data.galois_action_hom
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold height_correction_term_height_correction_bilinear_congruence
  rw [integer_matrix_height_bounds.inf_kernel_eq_of_subspace_below_kernel_diff h, integer_matrix_height_bounds.map_congr_on_submodule h, h_measure_bound_2]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
