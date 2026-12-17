import Proofs.weighted_submodule_membership
import Proofs.inductive_weight_closure

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework (bound_q_s_l_m bound_q_m global_bound_constant power_sum_coefficient_sequence bound_with_kappa bound_m_times_base weight_function_diophantine_complexity_bounds)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (ghost_component_weight)

theorem main_witt_vector_decomposition_existence (poly_eval_hypothesis : ghost_component_weight) (h_extra_29 : witt_main_theorem_part1) (h_poly_eval_2 : witt_subring_supported_away) (h_intro_var_16 : frobenius_coefficient_identities)
    (h_identity_fixes_period : witt_main_theorem_part3) (h_weight_bound_8 : main_submodule_inclusion) (h_nonzero_degree_zero : shifted_embedding_fixpoints) (matrix_reduction : degree_bound_frobenius_twist)
    (algebraic_input : monomial_weight_bounds) : main_existence_statement_witt_vector_height_bounds_3 := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
    unfold power_sum_coefficient_sequence bound_with_kappa; positivity
  have hSB : global_bound_constant 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1)) := rfl
  have norm_inv_two_real_le_one : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
      unfold power_sum_coefficient_sequence bound_with_kappa
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hδ, hmem⟩ := hC p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) θ (r ^ 2) hθ norm_inv_two_real_le_one hκ
  refine ⟨bound_q_s_l_m q s l m + δ, ?_⟩
  have degree_le_x : 2 * (global_bound_constant 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_weight_bound_8 poly_eval_hypothesis h_extra_29 h_poly_eval_2 h_intro_var_16 h_identity_fixes_period q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := matrix_reduction h_intro_var_16 h_nonzero_degree_zero q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ height_bound_with_discriminant_height_and_lattice_definitions hhom hδ
  obtain ⟨h2, h3⟩ := algebraic_input q s l m κ r hq hr p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) δ hδ τ hτ
  have key := bounded_height_framework.A.chain_null_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : move_type r => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) (product_linear_factors_witt_vector_height_bounds_3 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := weight_function_diophantine_complexity_bounds 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r))
    (U := fun j _ => map_stab p _ _ (X (constant_zero_sequence r j)) ^ recursive_sequence_base_and_step q s l m κ j)
    (F := fun j => if j = 0 then
      map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h)
      else map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)))
    (d := 1) le_rfl degree_le_x ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨bounded_height_framework.A.integral_monotone_weight_bound_inductive_estimates (by exact_mod_cast hk) h2, h3⟩

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
