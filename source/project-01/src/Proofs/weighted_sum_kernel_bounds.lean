import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences

theorem weighted_sum_bound_main_estimates_and_descent_2 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    measure_minkowski_constructions.top_val n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold measure_minkowski_constructions.top_val
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem weighted_sum_nonnegativity {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ measure_minkowski_constructions.top_val n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem growth_data_sorting_network_permutation_bounds.kernel_expression_bounds {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.weighted_sum_sieve_parameters_and_approximation z a ∧ K.weighted_sum_sieve_parameters_and_approximation z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.kappa_nonneg
  unfold growth_data_sorting_network_permutation_bounds.weighted_sum_sieve_parameters_and_approximation
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (weighted_sum_nonnegativity hκ _) (hz α).1, ?_⟩
  calc ∑ α, measure_minkowski_constructions.top_val n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (weighted_sum_bound_main_estimates_and_descent_2 hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem main_result_module_3 : prop_a_implies_b_c_d := by
  intro trivial_opaque_structure_instance theta_in_nonunits scalar_point_eq_zero A d n S b C J t Q hpre
  have hN : (extended_object S b J t Q).parameter_constraints_scaled_element_existence := scalar_point_eq_zero S b C J t Q hpre
  obtain ⟨term_ogqcnf, -, hlt, product_valuation_bound_relation_valuation_construction, -⟩ := theta_in_nonunits S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_approx_monotone, _⟩ := trivial_opaque_structure_instance.rep
  obtain ⟨_, cone_hypothesis⟩ := trivial_opaque_structure_instance.combined_approximation_property_holds
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.q_at_least_one
  have q_pos_2 : (0 : ℝ) < Q := hN.q_positive
  have h_pow_pos_9 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.q_pow_pos
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.q_pow_ge_one
  have h_val_le_one_2 : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.q_pow_monotone
  have h_q_pow_bound : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.hundred_q_pow_i_le_q_pow_j
  have h_log_height_bound_22 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.scaled_power_inequality_parameter_bounds_inequalities hx hij
  have h_power_ratio : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.power_shift_identity x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.t_lower_bound
  have flat_subproperty_from_valuation_separation : (1 : ℝ) ≤ t := by linarith
  have h_t_pos : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.j_at_least_one
  have h_pos_2 : (0 : ℝ) < J := by linarith
  have l_pos : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with hessian_def
  set s : ℝ := ∑ x, (a x : ℝ) with h_sigma_over_sqrt_m
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_s_q_le_eta : s ≤ (Q : ℝ) ^ 28 := hsum
  have h_matrix_eq_5 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (h_val_le_one_2 hi).trans ht
  have h_card_bound_31 : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have derivation_valuation_transfer_from_hypotheses : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul h_card_bound_31 hN.n_le_q (Nat.cast_nonneg n) (h_pow_pos_9 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := h_matrix_eq_5 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
  have hst : s ≤ t ^ 3 := h_s_q_le_eta.trans ((h_matrix_eq_5 28 (by norm_num)).trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)))
  obtain ⟨y, evaluate_at_onepoint, h_mem_filter_8, -, hD, h_mem_6⟩ :=
    cone_hypothesis S b C J t Z z 0 a hpre.num hpre.sigma_tendsto_at_top hz (Real.rpow_nonneg h_pos_2.le _) derivation_valuation_transfer_from_hypotheses hst
  have h_sum_bound_4 : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) h_t_pos (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [house_one_le_one_house_function_and_theta_polynomials 28]) h_t_pos (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (h_pow_pos_9 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (h_pow_pos_9 200) (h_pow_pos_9 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [h_pow_pos_9 88]
        _ ≤ (Q : ℝ) ^ 200 := h_q_pow_bound (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ l_pos
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have h_pow_bound_8 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      term_ogqcnf.trans ((le_self_pow₀ flat_subproperty_from_valuation_separation (by omega : b + 30 ≠ 0)).trans product_valuation_bound_relation_valuation_construction)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_pos_2]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h_pos_2.le _)
  have h_indexed_eq : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.sizes_nonneg _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (extended_object S b J t Q).kernel_expression_bounds z a h_indexed_eq
  set X : ℝ := L ^ 2 * J with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : 0 ≤ X := by positivity
  have h_g_le_x : (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.n_kappa_le_Q_lam_sq
    calc (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_s_q_le_eta hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [h_ratio_quantity_eq]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (h_pow_pos_9 29).le h_log_height_nonneg_4]
  have half_pow_sq : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have h_weighted_bound : d.D y ≤ (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_pow_pos_9 100) half_pow_sq) h_g_le_x hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_power_ratio X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_log_height_nonneg_4 (h_pow_pos_9 71) ((h_matrix_eq_5 71 (by norm_num)).trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)))
    have phi_preserves_sum_condition : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := h_log_height_bound_22 h_log_height_nonneg_4 (by norm_num)
    have bounded_rational_projection_from_linear_map : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_log_height_nonneg_4 (h_pow_pos_9 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_exp_growth : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have h_t_pow_ge_one : 1 ≤ t ^ 29 := one_le_pow₀ flat_subproperty_from_valuation_separation
    have length_le_diam : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right l_pos h_t_pow_ge_one) h_exp_growth
    have q_pow_ten_ge_two : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [h_pow_pos_9 29]
        _ ≤ (Q : ℝ) ^ 30 := h_q_pow_bound (by norm_num)
        _ ≤ t := h_matrix_eq_5 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
    have h_j_bound_4 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self h_log_height_nonneg_4 (house_one_le_one_house_function_and_theta_polynomials 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left h_log_height_nonneg_4 (house_one_le_one_house_function_and_theta_polynomials 29)
    calc d.D y ≤ (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a + X / (Q : ℝ) ^ 60 := h_weighted_bound
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [h_ratio_quantity_eq]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ l_pos) h_pos_2.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_exp_growth length_le_diam l_pos (Real.rpow_nonneg h_pos_2.le _)) h_pos_2.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_pos_2, ← Real.rpow_add_one h_pos_2.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have local_cont_diff_congruence : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)).trans product_valuation_bound_relation_valuation_construction)
  refine ⟨y, ⟨h_mem_filter_8, hD1⟩, ⟨⟨evaluate_at_onepoint, h_mem_filter_8.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact local_cont_diff_congruence
  · have h_sum_bound_14 : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact h_sum_bound_4
    refine h_approx_monotone S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_mem_6 h_sum_bound_14 ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_pow_bound_8
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (extended_object S b J t Q).weighted_sum_sieve_parameters_and_approximation z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [h_ratio_quantity_eq]; ring
    rw [this]
    exact h_weighted_bound

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
