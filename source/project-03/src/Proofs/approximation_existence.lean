module
public import Proofs.witt_vector_teichmuller
public import Proofs.padic_weight_invariance
public import Proofs.weighted_valuation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem approximation_existence_main : approximation_existence_diophantine_approximation_bounds_3 := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA desc_factor h_extra_27 is_homogeneous_3 _ _ h_det_eq_3 _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, bounded_section_degree⟩ := witt_vector_main_result_diophantine_approximation_bounds_3 p n d t R F A E hF hA h_extra_27
  obtain ⟨sym_alg_map_eq, h_matrix_eq_5⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ field_extension_degree p indicator_none a), monomial a (Q.coeff a) with log_height_bound_3
  set quadratic_form_identities := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ field_extension_degree p indicator_none a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + quadratic_form_identities := by
    rw [log_height_bound_3, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have h_nat_degree_bound_3 : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : grid_index_type (fun _ : Option (Fin 3) => n))
      (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), P (field_extension_degree p ω a) →
      ∀ b ∈ (monomial a c : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (Fin 3) => n)).support, P (field_extension_degree p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have h_valuation_bound_8 : Qh ∈ weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (degree_weight_function_diophantine_approximation_bounds_3 d) E := by
    rw [log_height_bound_3]
    exact Submodule.sum_mem _ fun a ha =>
      mem_valuation_set_iff_val_eq.2 (h_nat_degree_bound_3 _ (· = E) a _ (mem_valuation_set_iff_val_eq.1 sym_alg_map_eq a (Finset.mem_filter.1 ha).1))
  have h_log_height_bound_22 : Qh ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_none 1 := by
    rw [log_height_bound_3]
    exact Submodule.sum_mem _ fun a ha => mem_closed_superlevel_iff.2 (h_nat_degree_bound_3 _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have h_log_bound_3 : quadratic_form_identities ∈ weight_eq_submodule p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (degree_weight_function_diophantine_approximation_bounds_3 d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_valuation_set_iff_val_eq.2 (h_nat_degree_bound_3 _ (· = E) a _ (mem_valuation_set_iff_val_eq.1 sym_alg_map_eq a (Finset.mem_filter.1 ha).1))
  have hlt : quadratic_form_identities ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_some2_or_none t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_closed_superlevel_iff.2 (h_nat_degree_bound_3 _ ((t : ℝ) ≤ ·) a _ (mem_closed_superlevel_iff.1 h_matrix_eq_5 a (Finset.mem_filter.1 ha).1))
  have hlg : quadratic_form_identities ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin 3) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) indicator_none 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_open_sublevel_iff.2 (h_nat_degree_bound_3 _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have ideal_restriction_norm_bound := refined_norm_intersection_statement_instance p n d t R F quadratic_form_identities E lam s M τ hd hF is_homogeneous_3 h_det_eq_3 h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_log_bound_3, hlt⟩, hlg⟩)
  have h_pow_bound_7 := norm_bound_under_polynomial_map p n d k R F Qh E hd hF desc_factor (Submodule.mem_inf.2 ⟨h_valuation_bound_8, h_log_height_bound_22⟩)
  obtain ⟨log_12_le_12, h_witness_45⟩ := Submodule.mem_inf.1 ideal_restriction_norm_bound
  obtain ⟨l_ne_one, linear_le_tower⟩ := Submodule.mem_inf.1 log_12_le_12
  refine ⟨lift_homogeneous_polynomial_map p n R F quadratic_form_identities, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 l_ne_one a ha).trans desc_factor, linear_le_tower⟩, h_witness_45⟩, ?_⟩
  have e : rename_algebra_hom p n R A - lift_homogeneous_polynomial_map p n R F quadratic_form_identities = lift_homogeneous_polynomial_map p n R F Qh := by
    rw [← bounded_section_degree, hsplit, map_add]
    ring
  rw [e]
  exact h_pow_bound_7

end bounded_height_framework.diophantine_approximation_bounds_2
