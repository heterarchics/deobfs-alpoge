module
public import Proofs.matrix_sieve_construction
public import Proofs.power_bound_rational_approx
public import Proofs.rational_approx_matrix
public import Proofs.fiber_counting_variance
public import Proofs.rational_scalar_approx
public import Proofs.step_function_norm_bounds
public import Proofs.bounded_path_discretization
public import Proofs.zeta_frobenius_convergence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.parameter_log_power_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private lemma partial_product_bound {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    iterate_step_gap_bounds.fin_pred g om i ≤ S := by
  unfold iterate_step_gap_bounds.fin_pred
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_transformed_sequence {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (scaled_error_bound_gamma γ e om i) := by
  unfold scaled_error_bound_gamma iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.fin_pred
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (h_card_sum_2.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_alternative_sequence {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (error_bound_no_gamma e om i) := by
  unfold error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem transform_preservation {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {V : Fin 2 → saturation_set → ℤ} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : decreasing_truncated_sequence_prop i₀ om) (om_le_s_minus_one : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : chain_and_tails_property ω S n (fun _ => ![om, om]) V) :
    chain_and_tails_property ω S n (fun _ => ![scaled_error_bound_gamma γ e om, error_bound_no_gamma e om]) V := by
  obtain ⟨hmeas, -, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hom
  have hS1 : 1 ≤ S := by have := om_le_s_minus_one 0 0; have := (om 0 0).2; linarith
  have h_max_bound_3 : ∀ i μ, (scaled_error_bound_gamma γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold scaled_error_bound_gamma iterate_step_gap_bounds.scaled_error_bound_gamma
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := partial_product_bound (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => om_le_s_minus_one j μ) i
    have h2 := om_le_s_minus_one i μ
    linarith
  have h_card_sum_bound_2 : ∀ i μ, (error_bound_no_gamma e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := om_le_s_minus_one i μ
    have h2 := om_le_s_minus_one (i + 1) μ
    linarith
  have hX : decreasing_truncated_sequence_prop n (scaled_error_bound_gamma γ e om) := by
    refine ⟨measurable_transformed_sequence h_card_sum_2 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_max_bound_3 m μ
    · unfold scaled_error_bound_gamma iterate_step_gap_bounds.scaled_error_bound_gamma
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : iterate_step_gap_bounds.fin_pred (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [iterate_step_gap_bounds.fin_pred]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ iterate_step_gap_bounds.fin_pred (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold iterate_step_gap_bounds.fin_pred
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have integer_matrix_one := house_zero_eq_zero_house_function_and_theta_polynomials m (by omega)
      have total_scale := house_zero_eq_zero_house_function_and_theta_polynomials (m - 1) (by omega)
      simp [scaled_error_bound_gamma, iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.fin_pred, hm0, integer_matrix_one, total_scale, he₀]
  have hY : decreasing_truncated_sequence_prop n (error_bound_no_gamma e om) := by
    refine ⟨measurable_alternative_sequence hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_card_sum_bound_2 m μ
    · unfold error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have integer_matrix_one := house_zero_eq_zero_house_function_and_theta_polynomials m (by omega)
      have total_scale := house_zero_eq_zero_house_function_and_theta_polynomials (m + 1) (by omega)
      simp [error_bound_no_gamma, iterate_step_gap_bounds.error_bound_no_gamma, integer_matrix_one, total_scale, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P h_weighted_homog_sum => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P h_weighted_homog_sum
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact h_max_bound_3 m μ
    · exact h_card_sum_bound_2 m μ



theorem log_bound_by_S_squared {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (h_log_nonneg_28 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_sigma_in_s : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have h_sigma_exists_2 : 0 < σ := by linarith
  have h_min_spec : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_sigma_exists_2.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_sigma_exists_2
  have h_log_g_nonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_log_nonneg_5 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith

theorem complex_log_bound_by_S_pow_30 {S G σ lam ρ₀ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (h_log_nonneg_28 : Real.log G ≤ S) (hσ : 1 ≤ σ)
    (h_sigma_in_s : σ ≤ S) (is_homogeneous_2 : 1 ≤ lam) (k_mul_lam_div_le_g : lam ≤ G) (h_psi_prop_4 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_log_g_nonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have l_pos : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) k_mul_lam_div_le_g
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have det_diophantine : 1 ≤ S ^ 3 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t2 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_log_nonneg_28 h_log_g_nonneg (by positivity)
  have sum_bounded_by_next_growth : 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 80 * (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul (by linarith) hL' l_pos (by positivity)
  have alg_dep_matroid_closure : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_power_bound_22 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have linear_bound_sq : (10 ^ 6 : ℝ) ≤ S ^ 25 := by
    calc (10 ^ 6 : ℝ) ≤ 100 ^ 25 := by norm_num
      _ ≤ S ^ 25 := pow_le_pow_left₀ (by norm_num) hS 25
  have t_pow_bound_2 : S ^ 30 = S ^ 5 * S ^ 25 := by ring
  have h5 : 0 ≤ S ^ 5 := by positivity
  have key : 10 ^ 6 * S ^ 5 ≤ S ^ 30 := by
    rw [t_pow_bound_2, mul_comm (10 ^ 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left linear_bound_sq h5
  have e2 : 4 * 10 ^ 4 * (4 * S ^ 3) * S = 160000 * S ^ 4 := by ring
  have g_inverse_lipschitz : 80 * (17 * S ^ 3) * (202 * S ^ 2) = 274720 * S ^ 5 := by ring
  nlinarith



private lemma power_dominance_for_large_S {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have g_inverse_lipschitz : S ^ 3 = S * S ^ 2 := by ring
  have eventually_property_c_at_top : S ^ 4 = S * S ^ 3 := by ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have ring_hom_row_transfer_2 : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [g_inverse_lipschitz]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [eventually_property_c_at_top]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem field_parameter_bounds {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (h_s_upper_bound : S ^ 50 ≤ G)
    (h_log_nonneg_28 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_sigma_in_s : σ ≤ S) (term_cwfroh : Real.log Hn ≤ S) (hk : 0 ≤ k) (h_alg_map_mem : k ≤ G)
    (ht₀ : 1 ≤ t₀) (theorem_implies : k * t₀ = lam) (k_mul_lam_div_le_g : lam ≤ G) (h_rho_lower : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, two_pow_le_ack_three, pow_four_le_two_pow, h_w_pos_2⟩ := power_dominance_for_large_S hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_s_ge_ten : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_s_upper_bound
  have h_pow_le_pow_28 : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have wronskian_valuation_bounds : (1 : ℝ) ≤ G := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have h_le_cube : G ≤ G ^ 3 := le_self_pow₀ wronskian_valuation_bounds (by norm_num)
  have term_vzvylp : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) h_min_spec.le
  have cube_expand : G ^ 3 = G * G ^ 2 := by ring
  have log_g_nonneg_2 : 0 ≤ Real.log G := Real.log_nonneg wronskian_valuation_bounds
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← theorem_implies]; ring
    rw [h1, cube_expand]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right k_mul_lam_div_le_g (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) h_min_spec.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) h_log_nonneg_28 log_g_nonneg_2 (by positivity)
    have bounded_height_and_index_main_implication : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have b_nonneg : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [cube_expand]
    exact mul_le_mul k_mul_lam_div_le_g hB' b_nonneg h_min_spec.le



theorem inverse_power_bounds_parameter_log_power_bounds {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (h_s_upper_bound : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (h_t0_le_lam : t₀ ≤ lam) (hk : 0 ≤ k) (h_alg_map_mem : k ≤ G) (pow_four_inv_four : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with h_x_def
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [h_x_def, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have filtered_set_2 : S * x = 1 := by rw [h_x_def]; field_simp
  have one_le_val : 0 < S ^ 50 := by positivity
  have h_min_spec : 0 < G := lt_of_lt_of_le one_le_val h_s_upper_bound
  have coeff_zero_ne : G⁻¹ ≤ x ^ 50 := by
    rw [h_x_def, inv_pow]
    exact inv_anti₀ one_le_val h_s_upper_bound
  have h_mul_vec_nonzero : 0 ≤ G⁻¹ := inv_nonneg.mpr h_min_spec.le
  have alg_dep_matroid_closure : 0 < S ^ 4 := by positivity
  have height_of_finite_family_nonneg : 0 < t₀ := lt_of_lt_of_le alg_dep_matroid_closure ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [h_x_def, inv_pow]
    exact inv_anti₀ alg_dep_matroid_closure ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ height_of_finite_family_nonneg h_t0_le_lam).trans hti
  have h_linear_independent_2 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (height_of_finite_family_nonneg.trans_le h_t0_le_lam).le
  have h_pair_data : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, filtered_set_2]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have h_kg_inv_le_one : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_min_spec]; exact h_alg_map_mem
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right h_kg_inv_le_one h_mul_vec_nonzero
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have h_lower_bound_7 : 0 < x ^ 9 := by positivity
      have h_bound_78 : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have q_lam_sq_nonneg : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left h_bound_78 hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs h_lower_bound_7.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ h_mul_vec_nonzero coeff_zero_ne 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


end additive_combinatorics_sieve.parameter_log_power_bounds
