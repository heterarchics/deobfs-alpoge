import Proofs.witt_operator_conjecture

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def inductive_lifting_condition : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : encoding_function_type W (m + 1)) (index_map_x : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : product_finite_type → ZMod (p ^ (m + 1))), full_level_property S U lam m ξ → full_level_property S U lam o index_map_x →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    (∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn lift_family_to (I : Set pair_index_type_entropy_decomposition_determinant)) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    (∃ N : filtration_pair W.M, norm_compatibility_condition (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0) true N ∧
      N.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) ∧ N.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1)) ∧
    ∃ N' : filtration_pair W.M, norm_compatibility_condition (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (o + 1)) index_map_x
        (fun b ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω)) false N' ∧
      N'.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) ∧ N'.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0)

def bool_indexed_selection : Prop := character_sum_invariance → hyp_one_meet_low → inductive_lifting_condition

def coefficient_matching_condition : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : encoding_function_type W (m + 1)) (index_map_x : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : product_finite_type → ZMod (p ^ (m + 1))) (c : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), full_level_property S U lam m ξ → full_level_property S U lam o index_map_x →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    (∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn lift_family_to (I : Set pair_index_type_entropy_decomposition_determinant)) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    index_map_x (fun b ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω))
                 (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0) (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def full_hypothesis_bundle_witt_vector_fundamentals : Prop := p_adic_separation_and_convergence → witt_vector_character_sum → inductive_lifting_condition → asymptotic_ratio_def → coefficient_matching_condition

def zmod_lift_discrete_transform : Prop := coefficient_matching_condition → universally_quantified_predicate fun S U lam m => level_comparison S U lam m two_column_witt_vector

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
