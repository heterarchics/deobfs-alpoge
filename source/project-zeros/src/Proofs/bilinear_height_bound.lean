module

public import Proofs.eventual_height_prime_bounds
public import Proofs.step_function_measure_bounds
public import Proofs.padic_matrix_height_bounds_2
public import Proofs.prime_sum_log_bound_3

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem d_property_for_large_C_bilinear_height_log_bound_3 {C : ℝ} (hC : 90 + 96 ≤ C) : d.auxiliary_condition_height_and_prime_bounds C := by
  intro k E h₀
  refine ⟨padic_matrix_height_bounds.ratio_P_n_Nprime E, padic_matrix_height_bounds.local_term_nonneg_padic_matrix_height_bounds E,
    fun s => padic_matrix_height_bounds.sum_log_primes_refined_bound d E (holds_for_C_ge_90_bilinear_height_log_bound_2 d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact padic_matrix_height_bounds.aggregated_inequality d E ℓ h₀ hu hoff fin hz

end additive_combinatorics_sieve.entropy_admissibility
