import Proofs.witt_operator_conjecture

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def inductive_lifting_condition : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : encoding_function_type W (m + 1)) (index_map_2 : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : saturation_set → ZMod (p ^ (m + 1))), full_level_property S U lam m ξ → full_level_property S U lam o index_map_2 →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    (∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn lift_family_to (I : Set pair_index_type_entropy_decomposition_determinant)) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    (∃ N : filtration_pair W.M, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0) true N ∧
      N.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) ∧ N.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1)) ∧
    ∃ N' : filtration_pair W.M, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (o + 1)) index_map_2
        (fun b ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω)) false N' ∧
      N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) ∧ N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0)

def bool_indexed_selection : Prop := character_sum_invariance → hyp_one_meet_low → inductive_lifting_condition

def coefficient_matching_condition : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : encoding_function_type W (m + 1)) (index_map_2 : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : saturation_set → ZMod (p ^ (m + 1))) (c : ℕ) (t : positive_valuation_set p), full_level_property S U lam m ξ → full_level_property S U lam o index_map_2 →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    (∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn lift_family_to (I : Set pair_index_type_entropy_decomposition_determinant)) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    index_map_2 (fun b ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω))
                 (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0) (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def full_hypothesis_bundle_witt_vector_fundamentals : Prop := p_adic_separation_and_convergence → witt_vector_character_sum → inductive_lifting_condition → asymptotic_ratio_def → coefficient_matching_condition

def zmod_lift_discrete_transform : Prop := coefficient_matching_condition → universally_quantified_predicate fun S U lam m => level_comparison S U lam m two_column_witt_vector

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
