import Proofs.witt_operator_conjecture

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def prop_condition_on_n_up : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : filtration_pair W.M),
    N.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) → N.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.eval_composed_with_w_nonzero else N'.eval_composed_with_w_nonzero)

def prop_condition_on_n_addition_universally_quantified : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (lift_family_to : product_finite_type → ZMod (p ^ (m + 1))) (N N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    N.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) → N.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (N'.up ⊞₂ N.up) (N'.eval_composed_with_w_nonzero ⊞₂ N.eval_composed_with_w_nonzero)
      (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
        teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)))

def smul_limit_convergence : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (lift_family_to : product_finite_type → ZMod (p ^ (m + 1))) (N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    N'.up = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.bounded_lattice_approximation p D c'
      (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
        teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
