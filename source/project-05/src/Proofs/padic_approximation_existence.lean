import Proofs.witt_vector_ideal_chain
import Proofs.weighted_ideal_membership
import Proofs.inductive_weight_closure

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

theorem main_theorem_concludes_p_adic_approximation_existence (h_intro_var_19 : frobenius_coefficient_identities) (witt_vector_map_rename_properties_2 : witt_vector_map_rename_properties) (h_transfer_9 : bivariate_poly_degree_swap) (matrix_reduction : conditional_polynomial_degree_bounds)
    (algebraic_input : weight_set_algebraic_closure) (finite_pow_swap : finite_prod_pow_erase_swap) (poly_eval_hypothesis : ghost_component_weight) (h_extra_46 : witt_main_theorem_part1) (h_poly_eval_2 : witt_subring_supported_away)
    (hInv : graded_subgroup_construction) (h_bound_64 : witt_vector_coefficient_valuation_bounds) (hRoot : puiseux_root_approximation) (h_last_component_9 : teichmuller_divisibility_implication) (eval_valuation_norm_bounds : weighted_homogeneous_ideal_bound)
    (var_lift_monomial : variable_lift_power_monomial) (h_param_9 : frobenius_power_monomial_lift) (h_intro_var_37 : homogeneous_decomposition_height_bound_framework_4) (h_identity_fixes_period : valuation_set_submodule_bounds)
    (h_weight_bound_11 : valuation_set_filtration_properties) : main_theorem_statement_height_bound_monomial_system_2 := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ power_sum_coefficient_sequence d q s l m κ (d + 1) := by
    unfold power_sum_coefficient_sequence bound_with_kappa
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1) := by omega
  have hSB : global_bound_constant d q r s l m κ =
      100 * d * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1)) := rfl
  have norm_inv_two_real_le_one : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ power_sum_coefficient_sequence d q s l m κ (d + 1) := by
      unfold power_sum_coefficient_sequence bound_with_kappa
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈
        scaled_span_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (L.root i) (r ^ 2) (L.root_coeff_injective i) norm_inv_two_real_le_one hκ
  choose h δ hh using cert
  refine ⟨total_degree_formula d (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) δ, ?_⟩
  rw [← finite_pow_swap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ]
  have degree_le_x : 2 * (global_bound_constant d q r s l m κ / 2) ≤ k := by omega
  refine bounded_height_framework.A.chain_null_membership (F := fun j => map_stab p (constant_level_map d r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (factored_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ j)) hd degree_le_x ?_ ?_ ?_
  · exact h_weight_bound_11 hInv h_bound_64 hRoot h_last_component_9 eval_valuation_norm_bounds var_lift_monomial h_param_9 h_intro_var_37
      (h_identity_fixes_period hInv h_bound_64 hRoot h_last_component_9 eval_valuation_norm_bounds var_lift_monomial h_param_9 h_intro_var_37) poly_eval_hypothesis h_extra_46 h_poly_eval_2 h_intro_var_19 witt_vector_map_rename_properties_2 q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact matrix_reduction h_intro_var_19 witt_vector_map_rename_properties_2 h_transfer_9 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := algebraic_input q s l m κ d r hd (by omega) hr p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨mem_closed_sublevel_iff.2 fun a ha => le_trans (mem_closed_sublevel_iff.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end bounded_height_framework.height_bound_framework.polynomial_data_structure
