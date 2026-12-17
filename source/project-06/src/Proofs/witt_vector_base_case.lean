import Proofs.weighted_submodule_membership
import Proofs.valuation_filtration_submodules

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework (scaled_span_submodule bound_q_s_l_m bound_r_s_l_m bound_s_l_m bound_s_l_m_alt bound_q_m global_bound_constant weight_function_diophantine_complexity_bounds)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (bound_div_16)
open bounded_height_framework.height_bound_framework.polynomial_data_structure.valuation_set_filtration_properties (ball_radius_monotone submodule_product_monotone_valuation_set_filtration_properties valuation_set_monotone_valuation_set_filtration_properties variable_in_unit_module nullspace_membership_step quantity_identities)

private theorem base_case_witt_vector_decomposition (q r s l m κ : ℕ) (τ : move_type r → ℝ) :
    weight_function_diophantine_complexity_bounds 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r) 0 =
      (bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta := by
  simp only [weight_function_diophantine_complexity_bounds, bounded_height_framework.height_bound_framework.height_bound_max_expression, height_bound_max_expression, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem main_inequality_hypothesis_holds : main_submodule_inclusion := by
  intro poly_eval_hypothesis h_extra_29 h_poly_eval_2 h_intro_var_16 h_identity_fixes_period q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ scaled_eval_bound_2 τ hτ
  obtain ⟨-, hS2, -⟩ := quantity_identities (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, tree_truncation_data, A, h1, h2⟩ := h_identity_fixes_period poly_eval_hypothesis h_extra_29 h_poly_eval_2 h_intro_var_16 q s l m κ r k hq hr hl hk p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ scaled_eval_bound_2
  have hc : 16 * bound_div_16 q r s l m κ ≤ global_bound_constant 1 q r s l m κ := by unfold bound_div_16; omega
  have h_pair_elim : (4 * bound_div_16 q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * bound_div_16 q r s l m κ ≤ k by omega)
  have hN : (2 * bound_div_16 q r s l m κ : ℝ) + bound_r_s_l_m r s l m + κ ≤ ((global_bound_constant 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * bound_div_16 q r s l m κ + bound_r_s_l_m r s l m + κ ≤ global_bound_constant 1 q r s l m κ / 2 by omega)
  have h_bound_34 : ∀ j, tree_truncation_data j ∈ build_submodule_family p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_mid, hlead⟩ := h2 j
    refine nullspace_membership_step (j := 0) (γ := weight_function_diophantine_complexity_bounds 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r))
      (ball_radius_monotone hd (by linarith)) ?_ fun _ => submodule_product_monotone_valuation_set_filtration_properties le_sup_left (valuation_set_monotone_valuation_set_filtration_properties h_pair_elim) hlead
    rw [base_case_witt_vector_decomposition]
    exact h_mid τ hτ
  have hy : map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
        aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) =
      variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
        map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data j * A j)]
  refine add_mem (submodule_product_monotone_valuation_set_filtration_properties le_sup_right (valuation_set_monotone_valuation_set_filtration_properties (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data j * A j =
    tree_truncation_data j * (variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.beta ^ bound_r_s_l_m r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_bound_34 j))
    (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_unit_module m move_type.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
