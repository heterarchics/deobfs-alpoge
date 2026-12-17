import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p o : ℕ}

private theorem private_embedding_property [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 b ω) := by
  have h := (coordinate_expansion_is_polynomial (ι := ι) (1 : transfer_structure_congruence p o) 2).comp
    (probabilistic_independence_bounds.equiv_is_measurable (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, probabilistic_independence_bounds.apply_group_element_at_index, Equiv.arrowCongr, finTwoEquiv]

private theorem update_eq_pair_eval (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => theta_specialization ι (single_finsupp_probabilistic_independence_bounds k.toNat : localization_at_prime_derivation_existence_localization p o)) false
      (theta_specialization ι (∑ k : Bool, (if k then z else 1) • single_finsupp_probabilistic_independence_bounds k.toNat : localization_at_prime_derivation_existence_localization p o)) =
      bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, theta_specialization, probabilistic_independence_bounds.binary_form_additive, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3]
  cases b <;> simp [bool_indexed_family_zmod, add_comm]

private theorem eq_sum_eval (z : ZMod (p ^ (o + 1))) :
    height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o) (o + 1) = closure_transfer_across_spans (∑ k : Bool, (if k then z else 1) • single_finsupp_probabilistic_independence_bounds k.toNat : localization_at_prime_derivation_existence_localization p o) := by
  simp [height_inv_real_le_two, closure_transfer_across_spans, add_comm]

theorem witt_transfer_property_holds : witt_transfer_property := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨private_embedding_property ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, bounded_of_succ⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.lift_additivity_formula z).map hφ := by
    refine filtration_pair.ext ?_ ?_
    · rw [up]
      change _ = transported_element hφ (X.lift_additivity_formula z).up
      rw [equivariant_zeta_structure.up_lift_formula, transported_element, val _ (.inl (is_fg_module_map_teichmuller_3 _ _)), eq_sum_eval]
      rfl
    · rw [bounded_of_succ]
      change _ = transported_element hφ (X.lift_additivity_formula z).bounded_of_succ
      rw [equivariant_zeta_structure.element_equals_zeta_hyp, transported_element, val _ (.inr (hyp_satisfies_property _ _))]
      rfl
  rw [← hNX, ← update_eq_pair_eval ι z]
  exact hN

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
