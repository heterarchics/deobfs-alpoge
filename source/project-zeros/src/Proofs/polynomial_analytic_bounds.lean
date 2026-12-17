module

public import Proofs.box_character_product

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.norm_polynomial_analytic_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant normed_smul_metric_space

theorem triangle_inequality_norm {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (x y : w.A.M.F) : norm_from_origin x ≤ dist x y + norm_from_origin y := by
  have h1 := dist_sq_expansion_normed_cone_structure x y
  have h2 := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := norm_nonneg_normed_cone_structure_3 x
  have h5 := norm_nonneg_normed_cone_structure_3 y
  nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin y - dist x y), sq_nonneg (norm_from_origin x - norm_from_origin y + dist x y)]

theorem square_le_implies_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem polynomial_bound_kR {T G σ' R k : ℝ} (analytic_approx : 1 ≤ T) (h_ideal_gen_prop : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (r_nonneg : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have wronskian_valuation_bounds_2 : 1 ≤ G := analytic_approx.trans h_ideal_gen_prop
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ analytic_approx (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have bounded_rational_projection_from_linear_map : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have bounded_height_and_index_main_implication : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR r_nonneg (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem polynomial_bound_sigma_hi {T G σ' hi k theta_automorphic_forms : ℝ} (analytic_approx : 1 ≤ T) (h_ideal_gen_prop : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (transition_matrix_existence : 0 ≤ k)
    (h_approx_cond_14 : σ' + hi ≤ k * σ') (h_claim_3 : 0 ≤ σ' + hi) (h : theta_automorphic_forms ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    theta_automorphic_forms ≤ 4 * (σ' * G * T) ^ 23 := by
  have wronskian_valuation_bounds_2 : 1 ≤ G := analytic_approx.trans h_ideal_gen_prop
  have h_sigma_exists : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := h_approx_cond_14.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) (pow_le_pow_right₀ analytic_approx (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 eval_rename_sum_inr_eq_aeval_map (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg h_sigma_exists _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg h_sigma_exists (by linarith)) (by linarith)) _
  calc theta_automorphic_forms ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg h_claim_3 (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem analytic_estimate_main_norm_polynomial_analytic_bounds {k c cs cp : ℕ} {m Θ hi analytic_tangent_kernel_series param_b_n_k_product : ℝ} (k_at_least_three : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (h_param_b : 0 ≤ param_b_n_k_product) (h_m_le_theta : m ≤ Θ) (hm0 : 0 ≤ m) (h_defect_lower_bound : 0 < cs → 1 ≤ Θ)
    (h_card_bijection : param_b_n_k_product ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * param_b_n_k_product + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) / 2 := by
  have two_k_le_38kq : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have h_pl_apply : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have h_sqrt_pos : 0 ≤ hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have h_c_ge_1000 : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : param_b_n_k_product ^ 2 ≤ 0 := by
      have := h_card_bijection
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have param_b_n_k_product_zero : param_b_n_k_product = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [param_b_n_k_product_zero, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := h_defect_lower_bound hpos
    have h_conj_apply : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with h_eval_2
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le h_conj_apply (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [h_eval_2]; linarith
    have h_exp_v_ge_one : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have h_product_le_v : param_b_n_k_product ≤ V := square_le_implies_le h_param_b (by linarith) (h_card_bijection.trans h_exp_v_ge_one)
    have mf_height_exponent_bound : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have v_bound : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left mf_height_exponent_bound (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [h_eval_2]; linarith
    have choice_2_aI1_n1_le_k0_2T : 14 * ((k : ℝ) + 1) * param_b_n_k_product ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (h_product_le_v.trans v_bound) h_param_b (by positivity)
    have choice_a_n1_bound : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have card_le_two_pow_T : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have choice_complex_product_le : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) := mul_nonneg (by positivity) h_sqrt_pos
    have le_two_pow_T := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) card_le_two_pow_T
    linarith

end spectral_character_approximation.global_zeta_properties.norm_polynomial_analytic_bounds
