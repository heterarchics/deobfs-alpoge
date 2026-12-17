import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p o : ℕ}

private theorem private_embedding_property [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    proper_analytic_action_data (fun ω b => bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0 b ω) := by
  have h := (coordinate_eval_is_measurable (ι := ι) (1 : transfer_structure_congruence p o) 2).comp
    (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, probabilistic_independence_bounds.adjugate_matrix_from_b, Equiv.arrowCongr, finTwoEquiv]

private theorem update_eq_pair_eval (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => G_composition ι (single_finsupp_probabilistic_independence_bounds k.toNat : localization_at_prime_derivation_existence_localization p o)) false
      (G_composition ι (∑ k : Bool, (if k then z else 1) • single_finsupp_probabilistic_independence_bounds k.toNat : localization_at_prime_derivation_existence_localization p o)) =
      bool_indexed_family_zmod (G_composition ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (G_composition ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, G_composition, probabilistic_independence_bounds.form_translation_formula, probabilistic_independence_bounds.vandermonde_smul_C]
  cases b <;> simp [bool_indexed_family_zmod, add_comm]

private theorem eq_sum_eval (z : ZMod (p ^ (o + 1))) :
    linear_form_shift (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o) (o + 1) = card_product_bound_T (∑ k : Bool, (if k then z else 1) • single_finsupp_probabilistic_independence_bounds k.toNat : localization_at_prime_derivation_existence_localization p o) := by
  simp [linear_form_shift, card_product_bound_T, add_comm]

theorem witt_transfer_property_holds : witt_transfer_property := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨private_embedding_property ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, eval_composed_with_w_nonzero⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.half_module z).map hφ := by
    refine filtration_pair.ext ?_ ?_
    · rw [up]
      change _ = map_field_element hφ (X.half_module z).up
      rw [equivariant_zeta_structure.element_up_equals_zeta, map_field_element, val _ (.inl (component_is_fg _ _)), eq_sum_eval]
      rfl
    · rw [eval_composed_with_w_nonzero]
      change _ = map_field_element hφ (X.half_module z).eval_composed_with_w_nonzero
      rw [equivariant_zeta_structure.element_equals_zeta_hyp, map_field_element, val _ (.inr (hyp_preserves_fg _ _))]
      rfl
  rw [← hNX, ← update_eq_pair_eval ι z]
  exact hN

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
