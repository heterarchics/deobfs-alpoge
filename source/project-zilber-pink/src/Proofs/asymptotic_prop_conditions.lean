import Proofs.witt_operator_conjecture

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def prop_condition_on_n_up : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : filtration_pair W.M),
    N.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) → N.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) → N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.bounded_of_succ else N'.bounded_of_succ)

def prop_condition_on_n_addition_universally_quantified : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (lift_family_to : saturation_set → ZMod (p ^ (m + 1))) (N N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    N.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) → N.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) → N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (N'.up ⊞₂ N.up) (N'.bounded_of_succ ⊞₂ N.bounded_of_succ)
      (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
        theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω)))

def smul_limit_convergence : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (lift_family_to : saturation_set → ZMod (p ^ (m + 1))) (N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) → N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.bounded_lattice_approximation p D c'
      (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
        theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω)))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
