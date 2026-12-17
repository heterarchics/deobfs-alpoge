import Proofs.teichmuller_frobenius_bound

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def p_adic_approximation_base : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ)
    (Z X : saturation_set → ZMod (p ^ n)) (L : ZMod (p ^ n) → filtration_pair W.M), encoding_properties ζ ξ κ → zeta_xi_axioms ζ ξ →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod Z X 0 b ω) → (∀ z, norm_compatibility_condition ζ ξ (bool_indexed_family_zmod Z X z) false (L z)) →
    teichmuller_shift_condition ξ (bool_indexed_family_zmod Z X 0) L

def p_adic_approximation_odd_step : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n)
    (V : Bool → saturation_set → ZMod (p ^ n)) (L : ZMod (p ^ n) → filtration_pair W.M), p ≠ 2 → zeta_xi_axioms ζ ξ →
    proper_analytic_action_data (fun ω b => V b ω) → teichmuller_shift_condition ξ V L → teichmuller_addition_condition ξ V L

def p_adic_approximation_decay : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (m : ℕ) (ζ : greedy_basis_inductive W (m + 1)) (ξ : encoding_function_type W (m + 1))
    (V : Bool → saturation_set → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → filtration_pair W.M), zeta_xi_axioms ζ ξ →
    proper_analytic_action_data (fun ω b => V b ω) → teichmuller_addition_condition ξ V L → ∀ (z y : witt_vector_over_Zp p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : witt_vector_over_Zp p, (WittVector.frobenius)^[D + m] x = z →
        witt_congruence_pair (units_to_order_iso_sub (witt_unitary_product L D x) • ξ V (embedding_matrix y) a) (ξ V (embedding_matrix (y + z)) a) (c / (p : ℝ) ^ D)

def witt_transfer_property : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (X : equivariant_zeta_structure o Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ), full_level_property S U lam o ξ →
    (∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) →
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 b ω) ∧
    ∀ z, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (o + 1)) ξ (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) z) false
      ((X.lift_additivity_formula z).map hφ)

def witt_transfer_initial_condition : Prop := universally_quantified_predicate fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (X : equivariant_zeta_structure o Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ), full_level_property S U lam o ξ →
    (∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) →
    ((X.lift_additivity_formula 0).map hφ).up =
      ξ (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0) (embedding_matrix 0) (Pi.single ((), Fin.last o) 1)

def witt_inductive_existence_witt_vector_fundamentals_3 : Prop := universally_quantified_predicate fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ index_map_2, full_level_property S U lam o index_map_2) → (level_comparison S U lam m fun _ => True) → asymptotic_frobenius_bound_witt_vector_fundamentals_2 S U lam →
    ∀ ξ, full_level_property S U lam m ξ → action_condition_algebraic_number_theory_minkowski (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
