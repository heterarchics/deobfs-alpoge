import Proofs.teichmuller_frobenius_bound
import Proofs.dense_subring_character

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def witt_vector_character_sum : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : encoding_function_type W (m + 1)) (index_map_2 : encoding_function_type W (o + 1)), full_level_property S U lam m ξ →
    full_level_property S U lam o index_map_2 → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (witt_vector_over_Zp p)), proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w →
      (∀ k, ∃ r : ℤ, (p : witt_vector_over_Zp p) ^ (o + 1) ∣ w () k - r) →
      index_map_2 (fun α ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def existence_of_N_def : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : encoding_function_type W (m + 1)) (index_map_2 : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : saturation_set → ZMod (p ^ (m + 1))), full_level_property S U lam m ξ → full_level_property S U lam o index_map_2 →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    (∃ N : filtration_pair W.M, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0) true N ∧
      N.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) ∧ N.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1)) ∧
    ∃ N' : filtration_pair W.M, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (o + 1)) index_map_2
        (fun b ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω)) false N' ∧
      N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) ∧ N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0)

def main_hypothesis_bundle_def : Prop := character_sum_invariance → hyp_one_meet_low → existence_of_N_def

def asymptotic_ratio_def : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (positive_valuation_set p)ˣ) (lift_family_to : saturation_set → ZMod (p ^ (m + 1))) (N N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    N.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) → N.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) → N'.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      witt_congruence_pair (units_to_order_iso_sub (N'.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t⁻¹)) •
          S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
            theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω)))
        (units_to_order_iso_sub (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) •
          S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
            theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ω)))
        (C / (p : ℝ) ^ D)

def operator_equality_def : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : encoding_function_type W (m + 1)) (index_map_2 : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : saturation_set → ZMod (p ^ (m + 1))) (c : ℕ) (t : positive_valuation_set p), full_level_property S U lam m ξ → full_level_property S U lam o index_map_2 →
    (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω) →
    index_map_2 (fun b ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0 b ω))
                 (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (bool_indexed_family_zmod lift_family_to (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) 0) (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def main_conjecture_def : Prop := p_adic_separation_and_convergence → witt_vector_character_sum → existence_of_N_def → asymptotic_ratio_def → operator_equality_def

def reduction_to_base_def : Prop := operator_equality_def → universally_quantified_predicate fun S U lam m => level_comparison S U lam m two_column_witt_vector

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
