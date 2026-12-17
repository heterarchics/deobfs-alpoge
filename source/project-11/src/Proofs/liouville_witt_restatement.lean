import Proofs.bivariate_diophantine_bound
import Proofs.parameter_inequality_bound
import Proofs.log_abs_poly_height_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial Liouville

theorem restatement_of_liouville_witt_cardinality : log_bound_from_main_diophantine_approximation_bounds_3 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF f_ten_is_top x y hx hy hxy hxH h_witness_8 hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, contrapositive_vanishing_witt_vector, _, _, hhk, h_quadratic_form_prop, hdk, hκ, _, _⟩ := hG'
  have from_membership : 1 ≤ k := by omega
  have d_le_k : d ≤ k := by omega
  have h_k_le_d : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have h_k_plus_e_le_k : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_quadratic_form_prop
  have h_lower_bound_4 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact f_ten_is_top (by simp [eval_two_var])
  have complexification_tensor_lift : 1 ≤ poly_coefficient_norm F := homogenization_diophantine_bounds.full_reduction_construction_lower_bound hF0
  have h_log_nonneg_3 : 0 ≤ Real.log (poly_coefficient_norm F) := Real.log_nonneg complexification_tensor_lift
  obtain ⟨H, h_diff_on_ball⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_diff_on_ball] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_remaining_5 : H ≤ x := h_diff_on_ball ▸ min_le_left _ _
  have h_elimination_bound : H ≤ y := h_diff_on_ball ▸ min_le_right _ _
  have one_le_h : 1 ≤ H := h_diff_on_ball ▸ le_min hx1 hy1
  have h_alg_indep_apply : 0 < H := by linarith
  have h_x_le_bound : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_diff_on_ball, h2]
      nlinarith
    · rw [h_diff_on_ball, h2]
      exact h1
  have h_witness_4 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_witness_8
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_diff_on_ball, h2]
      exact h1
    · rw [h_diff_on_ball, h2]
      nlinarith
  obtain ⟨scaled_square_minus_linear_minus_one, h_scaled_log_h⟩ : ∃ scaled_square_minus_linear_minus_one : ℝ, scaled_square_minus_linear_minus_one = Real.log H := ⟨_, rfl⟩
  rw [← h_scaled_log_h] at hT hcon
  unfold aux_j0qk at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (poly_coefficient_norm F) := by linarith
  have boolean_weight : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have h_nonneg_prod : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have valuation_compat_2 : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ scaled_square_minus_linear_minus_one := by
    have := mul_le_mul_of_nonneg_left hA1 valuation_compat_2
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ scaled_square_minus_linear_minus_one := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (poly_coefficient_norm F) ≤ scaled_square_minus_linear_minus_one := by
    have h1 : (Q : ℝ) * Real.log (poly_coefficient_norm F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (poly_coefficient_norm F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (poly_coefficient_norm F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (poly_coefficient_norm F)) =
          Q * Real.log (poly_coefficient_norm F) + (((J₀ : ℝ) + 1) * (1 + Real.log (poly_coefficient_norm F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (poly_coefficient_norm F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (poly_coefficient_norm F)) :=
      mul_le_mul_of_nonneg_right h_nonneg_prod (by linarith)
    linarith
  have algebra_map_mem : (k : ℝ) * (1 + Real.log (poly_coefficient_norm F)) ≤ scaled_square_minus_linear_minus_one := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (poly_coefficient_norm F))
    linarith
  have degree_le_x : (k : ℝ) * k ≤ scaled_square_minus_linear_minus_one := by linarith
  have scaled_expr_ge_one : 1 ≤ scaled_square_minus_linear_minus_one := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have h_pos_scaled : 0 < scaled_square_minus_linear_minus_one := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * scaled_square_minus_linear_minus_one := le_mul_of_one_le_right (by linarith) scaled_expr_ge_one
  have nonneg_scaled_diff : 0 ≤ (d : ℝ) * scaled_square_minus_linear_minus_one := mul_nonneg moller_character_formula h_pos_scaled.le
  have component_bound : 0 ≤ κ * scaled_square_minus_linear_minus_one := mul_nonneg hκ h_pos_scaled.le
  have h_log_nonneg_13 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_log_finrank_le : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → negation_vector v ≤ Real.log ((d : ℝ) + 2) +
      scaled_square_minus_linear_minus_one := by
    intro v hv1 h_bounded_growth
    have cons_le_sum_pairs : (0 : ℝ) < v := by linarith
    have h_v_ne_zero : v ≠ 0 := by exact_mod_cast cons_le_sum_pairs.ne'
    have modular_difference_expression_derivative : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [homogenization_diophantine_bounds.Liouville.abs_log_eq_log_abs h_v_ne_zero, abs_of_pos cons_le_sum_pairs, h_scaled_log_h, ← Real.log_mul modular_difference_expression_derivative
        h_alg_indep_apply.ne']
    exact Real.log_le_log cons_le_sum_pairs h_bounded_growth
  have scaled_bound : ∀ v : ℤ, H ≤ (v : ℝ) → scaled_square_minus_linear_minus_one ≤ negation_vector v := by
    intro v boolean_component_weight
    have cons_le_sum_pairs : (0 : ℝ) < v := by linarith
    have h_v_ne_zero : v ≠ 0 := by exact_mod_cast cons_le_sum_pairs.ne'
    rw [homogenization_diophantine_bounds.Liouville.abs_log_eq_log_abs h_v_ne_zero, abs_of_pos cons_le_sum_pairs, h_scaled_log_h]
    exact Real.log_le_log h_alg_indep_apply boolean_component_weight
  have rank_subset_le := h_log_finrank_le x hx1 h_x_le_bound
  have hensel_lift_result := h_log_finrank_le y hy1 h_witness_4
  have h_lhs_eq := scaled_bound x h_remaining_5
  have h_obtained_cond2 := scaled_bound y h_elimination_bound
  have h_scaled_bound_6 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ scaled_square_minus_linear_minus_one := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h_k_plus_e_le_k h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 transition_matrix_existence.le
    linarith
  have hlm : negation_vector (eval_two_var F x y) = Real.log |(eval_two_var F x y : ℝ)| :=
      homogenization_diophantine_bounds.Liouville.abs_log_eq_log_abs hm
  have v_lm_nonneg : 0 ≤ negation_vector (eval_two_var F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, matrix_j_def⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one := ⟨_, rfl⟩
  have j_squared_eq_neg_one : 0 < J := by
    rw [matrix_j_def]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_pos_scaled
  have conjecture_main_2 : J / 4 = ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one := by rw [matrix_j_def]; ring
  have scaled_sq_le_j : scaled_square_minus_linear_minus_one ≤ J := by rw [matrix_j_def]; linarith
  obtain ⟨lam, h_lam_lt_dim⟩ : ∃ lam : ℝ, lam = scaled_square_minus_linear_minus_one / J := ⟨_, rfl⟩
  obtain ⟨s, theorem_aux⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [theorem_aux]; positivity
  have h_lam_nonneg : 0 ≤ lam := by
    rw [h_lam_lt_dim]
    exact div_nonneg h_pos_scaled.le j_squared_eq_neg_one.le
  obtain ⟨τ, h_mid⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => negation_vector (evaluation_triple F x y l) / J := ⟨_, rfl⟩
  have h_entropy_bound_7 : ∀ l, τ l * J = negation_vector (evaluation_triple F x y l) := fun l => by rw [h_mid, div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_mid]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) j_squared_eq_neg_one.le
  have norm_nonneg_z : evaluation_triple F x y 0 = x := rfl
  have coordinate_satisfies_H : evaluation_triple F x y 1 = y := rfl
  have hz2 : evaluation_triple F x y 2 = eval_two_var F x y := rfl
  have hzJ : ∀ l, negation_vector (evaluation_triple F x y l) ≤ J / 4 := by
    intro l
    rw [conjecture_main_2]
    fin_cases l
    · show negation_vector x ≤ _
      linarith
    · show negation_vector y ≤ _
      linarith
    · show negation_vector (eval_two_var F x y) ≤ _
      linarith
  have log_height_division_bound : ∀ a c : ℝ, a ≤ c * scaled_square_minus_linear_minus_one → a / J ≤ c * lam := fun a c h => by
    rw [h_lam_lt_dim, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h j_squared_eq_neg_one.le
  have group_action_jet_smoothness : Real.log ((d : ℝ) + 2) ≤ s * scaled_square_minus_linear_minus_one := by
    rw [theorem_aux, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, h_analytic_2, h_nonneg_product_4⟩ := hN F hF f_ten_is_top
  have omega1_relation : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have rho_edge_bound : negation_vector (x * y * D) ≤ k * J := by
    have h1 := homogenization_diophantine_bounds.Liouville.log_abs_mul_subadditive_liouville (x * y) D
    have h2 := homogenization_diophantine_bounds.Liouville.log_abs_mul_subadditive_liouville x y
    have h_k_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left j_squared_eq_neg_one.le h_k_ge_one
    linarith
  have obtain_result : ∀ l, τ l = negation_vector (evaluation_triple F x y l) / J := fun l => by rw [h_mid]
  obtain ⟨p, hp, h_mem_filter_snd, hkp, h_homogeneous_in_set⟩ := hC J (evaluation_triple F x y) (phi_polynomial_shift F) poly_shift_sequence (exponent_sequence K (3 * h)) τ
    (gamma_sequence (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(h_entropy_bound_7 l).ge, le_of_mul_le_mul_right (by rw [h_entropy_bound_7 l]; linarith [hzJ l]) j_squared_eq_neg_one⟩)
    (fun i => ⟨homogeneous_bivariate_diophantine_bound hF.1 d_le_k from_membership complexification_tensor_lift (hQl.trans scaled_sq_le_j) i, eval_at_is_zero F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨h_diag_bound, h_height_ineq⟩ := parameter_inequality_bound_liouville_witt_cardinality hG h_pos_scaled h_obtained_cond2 matrix_j_def h_lam_lt_dim theorem_aux
        refine ⟨fun f => ⟨solution_bound_for from_membership j_squared_eq_neg_one.le 0 f, ?_, ?_, ?_⟩, ?_, h_diag_bound, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_at_zero_liouville_witt_cardinality]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_at_zero_liouville_witt_cardinality]
          fin_cases f
          · exact hzJ 1
          · show negation_vector 1 ≤ J / 4
            rw [homogenization_diophantine_bounds.Liouville.log_bound_for_small_integer (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_at_zero_liouville_witt_cardinality, eval_at_zero_liouville_witt_cardinality]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_at_zero_liouville_witt_cardinality, eval_at_zero_liouville_witt_cardinality]
          show _ ≤ ((K : ℕ) : ℝ) * (negation_vector y / J) + ((0 : ℕ) : ℝ) * (negation_vector 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact h_height_ineq
      · obtain ⟨h_gamma_bound_4, h_height_ineq_2⟩ := lam_bound_product_inequality hG h_pos_scaled h_lhs_eq h_obtained_cond2 matrix_j_def h_lam_lt_dim theorem_aux
        refine ⟨fun f => ⟨solution_bound_for from_membership j_squared_eq_neg_one.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, h_gamma_bound_4, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_at_succ]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_at_succ]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_at_succ, eval_at_succ]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_at_succ, eval_at_succ]
          exact h_height_ineq_2
      · omega)
    omega1_relation rho_edge_bound
  have h_sum_elim : τ 0 ≤ (1 + s) * lam := by
    rw [obtain_result 0]
    exact log_height_division_bound _ _ (by rw [norm_nonneg_z]; linarith)
  have h_tau_ne_zero : τ 1 ≤ (1 + s) * lam := by
    rw [obtain_result 1]
    exact log_height_division_bound _ _ (by rw [coordinate_satisfies_H]; linarith)
  have result_component : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [obtain_result 2]
    refine log_height_division_bound _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg moller_character_formula hs0) h_pos_scaled.le
    linarith
  obtain ⟨P, hP, h_ideal_neq⟩ := h_nonneg_product_4 x y hx hy hxy hm p hp hkp h_mem_filter_snd lam s τ h_lam_nonneg hs0 (g_nonzero_tau 0) h_sum_elim (g_nonzero_tau 1)
      h_tau_ne_zero (g_nonzero_tau 2) result_component
  exact h_ideal_neq (h_homogeneous_in_set P hP)

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
