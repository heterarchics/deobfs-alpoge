module

public import Proofs.eventually_node_condition
public import Proofs.degree_sieve_bound
public import Proofs.prime_sum_log_bound_3

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem degree_constant_lower_bound {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.node_condition C := by
  intro k E p hp
  obtain ⟨hD, h_sum_bound_3⟩ := sieve_approximation_bounds.degree_bound_with_error_terms d E (by norm_num : (0 : ℝ) ≤ 90)
    (holds_for_C_ge_90_bilinear_height_log_bound_2 d le_rfl) hC hp
  exact ⟨matroid_structure_entropy_decomposition_determinant_3.mass_evaluation_preserves_property E.tomatrix_step_function_data_structure E.fin (sieve_approximation_bounds.coprime_pair_nonzero_in_field_sieve_approximation_bounds_3_3 ℚ hp), hD, h_sum_bound_3⟩

end additive_combinatorics_sieve.entropy_admissibility
