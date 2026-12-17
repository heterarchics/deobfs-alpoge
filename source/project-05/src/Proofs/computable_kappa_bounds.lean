module
public import Proofs.k_sequence_abc_property
public import Proofs.radical_bound_prime
public import Proofs.stirling_factorial_bound
public import Proofs.log_inequality_bounds
public import Proofs.power_factorial_bound
public import Proofs.product_sum_inequality
public import Proofs.power_inequality_helpers
public import Proofs.factorial_approximation_convergence
public import Proofs.factorial_subset_decomposition
public import Proofs.primitive_recursive_closure
public import Proofs.primitive_recursive_computability_3

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

theorem K_composition_property {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    log_factorial_bound_property (bound_K0_B (K 0)) :=
  k_sequence_triple_property hK bound_by_four_pow stirling_inequality_squarefree_gap_density_2
    alias_equal_sums_powers_main

theorem computable_kappa_of_K {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    power_factorial_bound_property (bound_K0_a_B (K 0)) :=
  k_sequence_pair_property hK bound_by_four_pow power_factorial_bound_instance

theorem computable_sequence_of_K {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    factorial_factor_gap_property (sum_bound_K_m K) :=
  k_sequence_full_property hK factorial_perfect_power_bound_result main_result_product_sum_inequality power_inequality_module
    factorial_convergence_result main_result_38

theorem computability_triple_from_K {K : ℕ → ℕ} (hK : Computable K) :
    Computable (bound_K0_B (K 0)) ∧ Computable₂ (bound_K0_a_B (K 0)) ∧
      Computable (sum_bound_K_m K) := by
  obtain ⟨hF, hP⟩ := primitive_recursive_computability_main_result
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    computability_preservation_proposition.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
