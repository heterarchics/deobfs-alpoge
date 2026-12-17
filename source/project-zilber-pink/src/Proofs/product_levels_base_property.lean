import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

theorem product_levels_base_implies_property (h_intro_51 : p_adic_approximation_base) (upper_unipotent_element : p_adic_approximation_odd_step)
    (product : p_adic_approximation_decay) (levels : witt_transfer_property) (base : witt_transfer_initial_condition) :
    universally_quantified_predicate fun S U lam _ => asymptotic_frobenius_bound_witt_vector_fundamentals_2 S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.prime_bound_3; omega
  obtain ⟨equiv_extension_preserves_injectivity, tag_of⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := h_intro_51 p W (o + 1) _ ξ _ (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) (fun y => (X.lift_additivity_formula y).map hφ)
    hξ.2 hξ.1.1 equiv_extension_preserves_injectivity tag_of
  have submodule_extension_structure := upper_unipotent_element p W (o + 1) _ ξ _ _ odd hξ.1.1 equiv_extension_preserves_injectivity T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 equiv_extension_preserves_injectivity submodule_extension_structure z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem product_levels_base_extra_implies_property (h_intro_51 : p_adic_approximation_base) (upper_unipotent_element : p_adic_approximation_odd_step)
    (product : p_adic_approximation_decay) (levels : witt_transfer_property) (base : witt_transfer_initial_condition) (uniform_height_bound_for_genus_at_least_two : witt_inductive_existence_witt_vector_fundamentals_3) :
    action_hypothesis := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact uniform_height_bound_for_genus_at_least_two p W Dg S U lam m hU hI ok full agree
    (product_levels_base_implies_property h_intro_51 upper_unipotent_element product levels base p W Dg S U lam m hU hI ok) ξ hξ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
