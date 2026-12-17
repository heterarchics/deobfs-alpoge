module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.analytic_inequality_bounds


theorem analytic_inequality_under_constraints {G A ρ o supported_by_K_only θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (g_norm_bound : A ≤ G) (hρ : 2 ≤ ρ)
    (rho_lower_bound : ρ ≤ G) (ho : 0 < o) (h_inv_le_o : G⁻¹ ≤ o) (log_height_bound_4 : o ≤ ρ⁻¹) (supported_by_k_3 : 100 ≤ supported_by_K_only) (hθ : 0 < θ)
    (h_theta_rho_pos : θ ≤ ρ) (h_n_component : θ ≤ 4 * supported_by_K_only * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * supported_by_K_only * ρ ^ 2 * o
    (A * ρ) ^ 2 / (2 * t) + (e + κ) + 8 * A * ρ * θ ≤ A * γ ∧
    r * √(2 * (e + κ)) + ε + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    (A * (ρ + θ) + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + A * θ * (20 * ρ + 10 * θ) ≤ A * γ ∧
    2 * ρ * (e + 2 * θ) ≤ γ ∧
    2 * ρ * ((ρ + θ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1)) ≤ γ := by
  intro t r r' ε γ
  have ht : t = G ^ 6 := rfl
  have hr : r = 2 * G ^ 2 := rfl
  have hr' : r' = 4 * G ^ 7 := rfl
  have hε : ε = (100 * G ^ 3)⁻¹ := rfl
  have hγ : γ = c * supported_by_K_only * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have h_min_spec : 0 < G := by linarith
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have h_delta_bound_3 : 0 < ρ := by linarith
  have spec_map_comp_eq : 0 < supported_by_K_only := by linarith
  have h_cb_witness : θ ≤ G := h_theta_rho_pos.trans rho_lower_bound
  have gram_det_to_integrality : 0 < 2 * G ^ 6 := by have := pow_pos h_min_spec 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have h_iso : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG h_min_spec.le]
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← hu_def] at h_inv_le_o
  have hu0 : 0 < u := by rw [hu_def]; exact inv_pos.mpr h_min_spec
  have hu : G * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ h_min_spec.ne'
  have house_pow_le_pow_house : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have h_discriminant_eq_3 : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_kernel_nonzero_4 : 0 < u ^ 3 := pow_pos hu0 3
  have eps_u_sq_eq_k_sq : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [hu_def]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have h_exp_eq : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, hu_def]; ring
  rw [h_exp_eq] at hX
  have h_delta_nonneg_3 : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have h_degree_bound_30 : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 h_delta_nonneg_3.le]
  have delta_bound_2 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one h_delta_nonneg_3.le hδ1 (by norm_num)
  have h_log_height_nonneg_4 : 0 ≤ e + 2 * κ := by linarith
  have h_norm_bound_43 : e + 2 * κ ≤ δ ^ 2 := hX.trans delta_bound_2
  have g_delta_eq : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * house_pow_le_pow_house 1
  have h_delta_pow_eq : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * house_pow_le_pow_house 2
  have delta_pow_eq : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * house_pow_le_pow_house 6
  have pow_eq_frac : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * house_pow_le_pow_house 7
  have h_pow_le_u2 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_u_le_eighth : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have r_nonneg : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt h_norm_bound_43
      _ = δ := Real.sqrt_sq h_delta_nonneg_3.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have log_height_nonneg : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_log_height_nonneg_4 _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h_log_height_nonneg_4 hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul h_delta_nonneg_3.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have alg_hom_to_integral_closure : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have h_choice_8 : A * ρ ≤ G * G := mul_le_mul g_norm_bound rho_lower_bound h_delta_bound_3.le h_min_spec.le
    have h := mul_le_mul h_choice_8 h_choice_8 (mul_pos h_poly_coeff_nonneg h_delta_bound_3).le (mul_pos h_min_spec h_min_spec).le
    rw [div_le_iff₀ gram_det_to_integrality, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * house_pow_le_pow_house 2]
    linarith
  have e_plus_kappa_le_u_sq : e + κ ≤ u ^ 2 := by linarith
  have h_kappa_le_sq : κ ≤ u ^ 2 := by linarith
  have cubic_over_hundred_le_square : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have h_ineq_9 : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have right_mul_is_lie_hom : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR r_nonneg (by linarith)
    linarith
  have sqrt_upper_bound : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have f_alg_map : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul g_norm_bound (by linarith) (by linarith) h_min_spec.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg h_poly_coeff_nonneg.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ gram_det_to_integrality, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * house_pow_le_pow_house 2]
    linarith
  have upper_half_part : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ gram_det_to_integrality, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * house_pow_le_pow_house 2]
    linarith
  have h_bound_u_sq : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY log_height_nonneg (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have main_ineq : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have j_sigma_mul_epsilon_sigma : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul rho_lower_bound (show e ≤ δ by linarith) he h_min_spec.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = supported_by_K_only * ρ ^ 2 * o := ⟨_, rfl⟩
  have h_intro : c * supported_by_K_only * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [eps_u_sq_eq_k_sq, h_intro]
  have h_deep_component : 400 ≤ supported_by_K_only * ρ ^ 2 := by
    linarith [mul_le_mul supported_by_k_3 (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) h_delta_bound_3.le]) (by norm_num) spec_map_comp_eq.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right h_deep_component hu0.le
    have h2 := mul_le_mul_of_nonneg_left h_inv_le_o (mul_nonneg spec_map_comp_eq.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have h_rho_theta_bound_2 : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_n_component h_delta_bound_3.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg spec_map_comp_eq.le h_delta_bound_3.le) ho.le)
    rw [hK]; linarith
  have h_rho_bound_4 : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_n_component (sq_nonneg ρ)
    rw [hK]; linarith
  have theta_sq_bound_2 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right h_theta_rho_pos hθ.le]
  have h_rho_theta_bound : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left theta_sq_bound_2 h_delta_bound_3.le]
  have mul_le_bound_2 : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left h_rho_theta_bound_2 h_poly_coeff_nonneg.le
  have theta_sq_bound : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (theta_sq_bound_2.trans h_rho_theta_bound_2) h_poly_coeff_nonneg.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have h_alg_map_in_e : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have h_sl2_decomp : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg h_poly_coeff_nonneg.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have h_is_unit_5 : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right rho_lower_bound (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end spectral_character_approximation.matroid_extension.analytic_inequality_bounds
