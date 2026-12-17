module
public import Proofs.fibonacci_divisibility
public import Proofs.perfect_power_bound
public import Proofs.fibonacci_adjoin_root
public import Proofs.legendre_symbol_five
public import Proofs.prime_zmod_nonzero
public import Proofs.fibonacci_divisibility_2
public import Proofs.fibonacci_divisibility_3
public import Proofs.fibonacci_prime_divisibility_2
public import Proofs.fib_prime_factor_div
public import Proofs.prime_factor_sum_bounds_2
public import Proofs.fibonacci_golden_ratio_bounds
public import Proofs.squarefree_kernel_bounds
public import Proofs.fibonacci_golden_ratio
public import Proofs.fibonacci_prime_counting
public import Proofs.nat_pow_primrec

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

theorem kolmogorov_complexity_bound {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    log_prime_count_bound 10 (power_of_two_composite (K 63)) ∧ Computable power_of_two_composite :=
  ⟨fibonacci_divisibility_result hK alias_of_main_theorem_4 fib_prime_factor_divides_fib_quotient_named harmonic_prime_factor_bound_main
      fibonacci_golden_ratio_bundle
      (exact_divisor_not_square_divides_fib_rank_squarefree_gap_density_3 (prime_ne_zero_in_zmod_instance fib_mod_p_formula_squarefree_gap_density_2 quadratic_residue_5_mod_p_proof)
        (congruence_implies_no_square_division_2 fibonacci_divisibility_theorem))
      conditional_implication_chain_result main_theorem_restatement_2 fibonacci_main_theorem_restated,
    primrec_namespace_instance_equal_sums_powers_main⟩

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
