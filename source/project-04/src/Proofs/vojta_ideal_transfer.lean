import Proofs.valuation_covering_conditions
import Proofs.valuation_ring_transcendence
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_integral_closure_2.W
open transcendence_main_conjectures.W derivation_approximation_framework Set
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)

theorem W_main_result_from_multiple_hypotheses (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) (iterate_eval : transcendence_main_conjectures.W.valuation_encard_bound) (log : transcendence_main_conjectures.W.godel_class_exists) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.W.ideal_membership_transfer_ackermann_growth_bounds_2 := by
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ι _ ξ top s m g one rel color_branch_selection H
  refine pred_intersection_iff.2 fun O hO => ?_
  have s0 : s ≠ 0 := good_pair_M_positive (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have valuation_bound_submodule : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, h_intro_param_2, unit_submodule, norm_ratio_bound_special⟩ := color_branch_selection O hO.2
  obtain ⟨proj_to_j_ne, h_beta_3, hA⟩ := norm_ratio_bound_special.mem
  obtain ⟨complexified_derivative_map, paired_weight_bracket_h_e_op_o, -⟩ := norm_ratio_bound_special.shift_deriv
  obtain ⟨eisenstein_lambert_series, left_kernel_of_one_minus_eps⟩ := (lifted_char_poly_eval k K fg σ h paired_weight_bracket_h_e_op_o.tb).2 z D teichmuller_rep_eval
  have h0 : ∀ j, h j ≠ 0 := paired_weight_bracket_h_e_op_o.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', valuation_derivation_degree k σ A O' → (g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (instance_derivation k K fg σ h complexified_derivative_map paired_weight_bracket_h_e_op_o ∅ A β norm_ratio_bound_special).2 O' pa
    obtain ⟨a1, u, i, du, pi_pow_mem_A⟩ := pa
    obtain ⟨height_data_distance, valuation_subring_from_family, ⟨π, un⟩, two_le_W3_two_pow_2, -⟩ := valuation_extension_property_instance k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β proj_to_j_ne)).eq_or_lt with e | e
    · obtain ⟨w, h_world, hw⟩ := H O' u h i du (.inl ⟨fun j n => h_intro_param_2 (pi_pow_mem_A j n), range_subset_iff.2 fun j => h_intro_param_2 (hA j), c1 e⟩)
      obtain ⟨-, D', f', derivation_value_valuation_bound⟩ := c1 e
      rw [left_kernel_of_one_minus_eps D' f' w] at hw
      refine ⟨Q_a_le_J (t := 1) eisenstein_lambert_series h_beta_3 hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((det_valuation_bound_determinant_valuation_bounds_2 O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (derivation_value_valuation_bound a _ trivial (h_world b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [monomial_weight (h0 j), map_pow, e, one_pow, norm_ratio_bound_special.unit O' height_data_distance.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have vanishing_on_invertible_R_matrices : transcendence_basis_special_element k O' (Function.update u i β) i := injective_update height_data_distance.2 du.1 valuation_subring_from_family du.2.2 h_beta_3 e
      have update_u_mem_range : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact h_intro_param_2 proj_to_j_ne
        · rw [Function.update_of_ne q]
          exact h_intro_param_2 (pi_pow_mem_A j q)
      have open_ball : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := h_intro_param_2 m
        exact ((iterate_eval k K fg σ z D teichmuller_rep_eval ι ξ top s _ i one rel (range_subset_iff.2 update_u_mem_range)).2 O' π vanishing_on_invertible_R_matrices un).2.1 l a0
      have derivation_valuation_bound_from_generators := H O' _ h i vanishing_on_invertible_R_matrices (.inr fun j => by
        obtain ⟨a, idempotent_commutes_with_a⟩ := update_u_mem_range j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, idempotent_commutes_with_a]⟩)
      have hw := ((height_function_diameter_properties_from_analyticity k K fg σ z D teichmuller_rep_eval O' height_data_distance).2.1 _ i m g 1 (two_le_W3_two_pow_2 π un) (by rwa [Function.update_self])).1 derivation_valuation_bound_from_generators
      rw [left_kernel_of_one_minus_eps complexified_derivative_map paired_weight_bracket_h_e_op_o] at hw
      refine ⟨Q_a_le_J eisenstein_lambert_series h_beta_3 hw ((det_valuation_single_column_bound O' _ h _ i (valuation_extension_property_instance k K fg σ O' _ i (two_le_W3_two_pow_2 π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (open_ball β proj_to_j_ne h_beta_3), fun j => ?_⟩
      rw [monomial_weight (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (open_ball _ (hA j) (h0 j))
  have choice_I2_lower_bound := algebraic_integral_closure_valuation_characterization k K fg σ z D teichmuller_rep_eval A (algebraic_identity_TEPQ paired_weight_bracket_h_e_op_o.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 unit_submodule
  have choice_alpha_exponential_bound := fun j => (monomial_weight (h0 j)).1 (algebraic_integral_closure_valuation_characterization k K fg σ z D teichmuller_rep_eval A (algebraic_identity_TEPQ paired_weight_bracket_h_e_op_o.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 unit_submodule)
  have box_power := (O.valuation_le_one_iff β).2 (unit_submodule β proj_to_j_ne)
  rcases derivation_valuation_dichotomy k K fg σ z D teichmuller_rep_eval O hO with a | ⟨v, i, valuation_subring_approximation_truncation, un⟩
  · obtain ⟨w, h_world, hw⟩ := a (wronskian_det_derivation_valuation_bounds_6 D h / ∏ j, h j)
    refine ⟨w, h_world, bound_qa_le_j_negation_vector_bounds_3 (t := 1) eisenstein_lambert_series P0 h_beta_3 valuation_bound_submodule choice_I2_lower_bound (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (wronskian_det_derivation_valuation_bounds_6 D h))] at hw
  obtain ⟨-, subtype_base_element, -, -, complex_sum_le, -⟩ := valuation_extension_property_instance k K fg σ O v i valuation_subring_approximation_truncation
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨is_special_valuation_point, integrated_slice_measure, -⟩, r⟩ := lifted_char_poly_eval k K fg σ v valuation_subring_approximation_truncation.1
    refine ⟨v, subtype_base_element, bound_qa_le_j_negation_vector_bounds_3 eisenstein_lambert_series P0 h_beta_3 valuation_bound_submodule choice_I2_lower_bound q ?_⟩
    rw [(r z D teichmuller_rep_eval).2 is_special_valuation_point integrated_slice_measure h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (complex_sum_le is_special_valuation_point integrated_slice_measure h).1 _
  rcases log k K fg σ z D teichmuller_rep_eval O v h i (s ^ 4) valuation_subring_approximation_truncation un (fun j => ⟨unit_submodule _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (choice_alpha_exponential_bound j))⟩) with a | ⟨i₀, y, vanishing_on_invertible_R_matrices, e, r⟩
  · exact ⟨v, subtype_base_element, bound_qa_le_j_negation_vector_bounds_3 (t := 1) eisenstein_lambert_series P0 h_beta_3 valuation_bound_submodule choice_I2_lower_bound (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ vanishing_on_invertible_R_matrices (.inr fun j => ?_)
  obtain ⟨a, idempotent_commutes_with_a⟩ := h_intro_param_2 (hA j)
  obtain ⟨b, matrix_dim⟩ := h_intro_param_2 (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, matrix_dim, c, e]⟩
  · exact ⟨a, b, by rw [idempotent_commutes_with_a, matrix_dim]; exact r j c⟩

end transcendence_main_conjectures.valuation_integral_closure_2.W
