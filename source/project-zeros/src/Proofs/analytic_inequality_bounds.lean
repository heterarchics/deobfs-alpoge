module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.analytic_inequality_bounds

theorem exp_lower_bound_at_two {E : ℝ} (hE : 2 ≤ E) : 7 ≤ Real.exp E := by
  have h1 := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h3 : Real.exp 2 ≤ Real.exp E := Real.exp_le_exp.mpr hE
  linarith

theorem main_polynomial_inequality {G E supported_by_K_only R' positive_dot_set galois_ring_of_integers : ℝ} {K : ℕ} (hG : Real.exp E = G) (hE : 2 ≤ E) (implication_chain : 1 ≤ galois_ring_of_integers)
    (supported_by_k_3 : 1 ≤ supported_by_K_only) (supported_by_bound_2 : supported_by_K_only ≤ G) (hR' : 1 ≤ R') (r_le_g_sq : R' ≤ G ^ 2) (hB : 0 ≤ positive_dot_set) (h_bound_ge : positive_dot_set ≤ G) :
    galois_ring_of_integers * supported_by_K_only ^ 2 * R' * (positive_dot_set + 1 + Real.log (2 * R' * (1 + 2 * K * (4 * G ^ 7)) /
      (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹)) ^ 2 ≤ 10 ^ 4 * galois_ring_of_integers * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
  have h_derivation_bounds : 7 ≤ G := hG ▸ exp_lower_bound_at_two hE
  have h_min_spec : 0 < G := by linarith
  have h_lt_two_pow_2 : E ≤ G := by have := Real.add_one_le_exp E; linarith
  have h_log_nonneg_57 : Real.log G = E := by rw [← hG, Real.log_exp]
  have is_min_on_point : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
  have hℓ : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  have h_pow_pos_10 : 0 < G ^ 7 := pow_pos h_min_spec 7
  have hmid : 0 ≤ 2 * (K : ℝ) * (4 * G ^ 7) := by positivity
  have hX : 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) / (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ =
      2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) := div_inv_eq_mul _ _
  rw [hX]
  have hX1 : 1 ≤ 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ (by linarith)))
  have h_max_bound_4 : 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) ≤
      16 * ((K : ℝ) + 1) ^ 9 * G ^ 89 := by
    have h1 : 1 + 2 * (K : ℝ) * (4 * G ^ 7) ≤ 8 * G ^ 7 * ((K : ℝ) + 1) := by
      have : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    calc 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80)
        ≤ 2 * G ^ 2 * (8 * G ^ 7 * ((K : ℝ) + 1)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h1 (by linarith) (by positivity))
            (by positivity)
      _ = 16 * ((K : ℝ) + 1) ^ 9 * G ^ 89 := by ring
  have h_log_x_ge_one : Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80)) ≤
      15 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
    calc _ ≤ Real.log (16 * ((K : ℝ) + 1) ^ 9 * G ^ 89) := Real.log_le_log (by linarith) h_max_bound_4
      _ = Real.log 16 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow, h_log_nonneg_57]
        push_cast; ring
      _ ≤ 15 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num); linarith
  have h_log_nonneg_59 := Real.log_nonneg hX1
  have hB0 : 0 ≤ positive_dot_set + 1 + Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) *
      (((K : ℝ) + 1) ^ 8 * G ^ 80)) := by linarith
  have b_le_g_sub_u : positive_dot_set + 1 + Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) *
      (((K : ℝ) + 1) ^ 8 * G ^ 80)) ≤ 93 * G * (1 + Real.log ((K : ℝ) + 1)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ G - 1) hℓ]
  have hc : galois_ring_of_integers * supported_by_K_only ^ 2 * R' ≤ galois_ring_of_integers * G ^ 4 := by
    have h1 : supported_by_K_only ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) supported_by_bound_2 2
    have h2 : supported_by_K_only ^ 2 * R' ≤ G ^ 2 * G ^ 2 := mul_le_mul h1 r_le_g_sq (by linarith) (by positivity)
    calc galois_ring_of_integers * supported_by_K_only ^ 2 * R' = galois_ring_of_integers * (supported_by_K_only ^ 2 * R') := by ring
      _ ≤ galois_ring_of_integers * (G ^ 2 * G ^ 2) := mul_le_mul_of_nonneg_left          h2 (by linarith)
      _ = galois_ring_of_integers * G ^ 4 := by ring
  have hsq := pow_le_pow_left₀ hB0 b_le_g_sub_u 2
  have valuation_compat_3 : 0 ≤ galois_ring_of_integers * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  calc _ ≤ galois_ring_of_integers * G ^ 4 * (93 * G * (1 + Real.log ((K : ℝ) + 1))) ^ 2 :=
        mul_le_mul hc hsq (sq_nonneg _) (mul_nonneg (by linarith) (by positivity))
    _ = 8649 * (galois_ring_of_integers * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by ring
    _ ≤ 10 ^ 4 * (galois_ring_of_integers * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) valuation_compat_3
    _ = _ := by ring

theorem scaled_expression_bounds {G galois_ring_of_integers H : ℝ} {K : ℕ} (hG : 7 ≤ G) (implication_chain : 1 ≤ galois_ring_of_integers)
    (hH : H = 10 ^ 4 * galois_ring_of_integers * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :
    0 ≤ 4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ∧
      4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ≤
        10 ^ 30 * galois_ring_of_integers * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
  have h_min_spec : 0 < G := by linarith
  have valuation_compat_3 : 0 < galois_ring_of_integers := by linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hℓ : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  have hL : 4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 =
      32 * 10 ^ 24 * G ^ 62 * (H + 1) := by
    rw [inv_pow, div_inv_eq_mul]; ring
  have analytic_approx : 1 ≤ 10 ^ 4 * galois_ring_of_integers * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) implication_chain) (one_le_pow₀ (by linarith)))
      (one_le_pow₀ (by linarith))
  have h_alg_indep_apply : 0 ≤ H := by rw [hH]; linarith
  have one_le_h : H + 1 ≤ 2 * (10 ^ 4 * galois_ring_of_integers * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by
    rw [hH]; linarith
  rw [hL]
  refine ⟨by positivity, ?_⟩
  calc 32 * 10 ^ 24 * G ^ 62 * (H + 1)
      ≤ 32 * 10 ^ 24 * G ^ 62 * (2 * (10 ^ 4 * galois_ring_of_integers * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left one_le_h (by positivity)
    _ = 64 * 10 ^ 28 * (galois_ring_of_integers * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by ring
    _ ≤ 10 ^ 30 * (galois_ring_of_integers * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem kappa_and_delta_bounds {G A intermediate_field_witness δ κ : ℝ} {K : ℕ} (hG : 7 ≤ G) (hA : 1 ≤ A) (g_norm_bound : A ≤ G)
    (hδ1 : intermediate_field_witness = (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹) (hδ : 0 ≤ δ) (delta_prime_eq : δ ≤ intermediate_field_witness)
    (hκ : κ = A * δ * (4 * G ^ 7)) :
    0 ≤ κ ∧ κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ ∧ (10 ^ 6 * G ^ 13)⁻¹ ^ 4 + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4 ∧
      intermediate_field_witness ≤ G⁻¹ ∧ intermediate_field_witness ≤ 1 ∧ 0 < intermediate_field_witness := by
  have h_min_spec : 0 < G := by linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hK0 : (0 : ℝ) < K + 1 := by linarith
  have hP : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 8 := one_le_pow₀ hK1
  have g_pow_pos : 0 < G ^ 80 := pow_pos h_min_spec 80
  have h_inv_pos_2 : 0 < intermediate_field_witness := by rw [hδ1]; positivity
  have h_eventually_2 : intermediate_field_witness ≤ (G ^ 80)⁻¹ := by
    rw [hδ1]; exact inv_anti₀ g_pow_pos (le_mul_of_one_le_left g_pow_pos.le hP)
  have h_g_le_pow : G ≤ G ^ 80 := le_self_pow₀ (by linarith) (by norm_num)
  have h_inv_le_2 : intermediate_field_witness ≤ G⁻¹ := h_eventually_2.trans (inv_anti₀ h_min_spec h_g_le_pow)
  have h_fourth_5 : intermediate_field_witness ≤ 1 := h_inv_le_2.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_nonneg_expression : 0 ≤ κ := by rw [hκ]; exact mul_nonneg (mul_nonneg (by linarith) hδ) (by positivity)
  have h_kappa_ge_one : κ ≤ 4 * G ^ 8 * intermediate_field_witness := by
    rw [hκ]
    calc A * δ * (4 * G ^ 7) ≤ G * intermediate_field_witness * (4 * G ^ 7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul g_norm_bound delta_prime_eq hδ h_min_spec.le) (by positivity)
      _ = 4 * G ^ 8 * intermediate_field_witness := by ring
  have z_sub_x_ne_zero : G ^ 8 * (G ^ 8)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h_cone_bound_3 : 4 * G ^ 8 * (G ^ 80)⁻¹ = 4 * (G ^ 72)⁻¹ := by
    calc 4 * G ^ 8 * (G ^ 80)⁻¹ = 4 * (G ^ 8 * (G ^ 8)⁻¹) * (G ^ 72)⁻¹ := by
          rw [show G ^ 80 = G ^ 8 * G ^ 72 by ring, mul_inv]; ring
      _ = 4 * (G ^ 72)⁻¹ := by rw [z_sub_x_ne_zero]; ring
  have h_lower_bound_29 : (4 : ℝ) ≤ G ^ 72 :=
    (by linarith : (4 : ℝ) ≤ G).trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_inv_le : 4 * (G ^ 72)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_lower_bound_29
  have h_kappa_exp_eq : κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ := by
    calc κ ≤ 4 * G ^ 8 * intermediate_field_witness := h_kappa_ge_one
      _ = (((K : ℝ) + 1) ^ 8)⁻¹ * (4 * G ^ 8 * (G ^ 80)⁻¹) := by rw [hδ1, mul_inv]; ring
      _ = (((K : ℝ) + 1) ^ 8)⁻¹ * (4 * (G ^ 72)⁻¹) := by rw [h_cone_bound_3]
      _ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_inv_le (by positivity)
      _ = _ := mul_one _
  have h_le_bound_4 : 2 * κ ≤ 8 * (G ^ 72)⁻¹ := by
    have h4 : 4 * G ^ 8 * intermediate_field_witness ≤ 4 * G ^ 8 * (G ^ 80)⁻¹ :=
      mul_le_mul_of_nonneg_left h_eventually_2 (by positivity)
    rw [h_cone_bound_3] at h4; linarith
  have ha : (10 ^ 6 * G ^ 13)⁻¹ ^ 4 = (10 ^ 24 * G ^ 52)⁻¹ := by rw [inv_pow]; congr 1; ring
  have hb : ((200 * G ^ 9)⁻¹) ^ 4 = (1600000000 : ℝ)⁻¹ * (G ^ 36)⁻¹ := by
    rw [inv_pow, ← mul_inv]; congr 1; ring
  have hu : (G ^ 72)⁻¹ ≤ ((7 : ℝ) ^ 36)⁻¹ * (G ^ 36)⁻¹ := by
    rw [show G ^ 72 = G ^ 36 * G ^ 36 by ring, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hG 36))
      (by positivity)
  have hA' : (10 ^ 24 * G ^ 52)⁻¹ ≤ (10 ^ 24 : ℝ)⁻¹ * (G ^ 36)⁻¹ := by
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) (by positivity)
  have hu0 : 0 ≤ (G ^ 36)⁻¹ := by positivity
  have hnum : (10 ^ 24 : ℝ)⁻¹ + 8 * ((7 : ℝ) ^ 36)⁻¹ ≤ (1600000000 : ℝ)⁻¹ := by norm_num
  have H_product_rule := mul_le_mul_of_nonneg_right hnum hu0
  refine ⟨h_nonneg_expression, h_kappa_exp_eq, ?_, h_inv_le_2, h_fourth_5, h_inv_pos_2⟩
  rw [ha, hb]
  nlinarith

theorem linear_log_cubic_bound {G : ℝ} (hG : 7 ≤ G) :
    (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ≤ ((100 * G ^ 3)⁻¹ / (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7))) ^ 4 := by
  have h_min_spec : 0 < G := by linarith
  have h : (10 ^ 6 * G ^ 13)⁻¹ ≤ (100 * G ^ 3)⁻¹ / (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7)) := by
    rw [div_eq_mul_inv, ← mul_inv,
      show 100 * G ^ 3 * (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7)) = 128000 * G ^ 13 by ring]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact pow_le_pow_left₀ (by positivity) h 4

theorem kappa_power_product_bound {X κ : ℝ} {K : ℕ} (hX : 0 ≤ X) (hκ : 0 ≤ κ) (h_kappa_4 : κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹)
    (hK : 152 * X ^ (152 : ℝ) ≤ K) : 152 * X ^ (152 : ℝ) * (((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 := by
  have is_min_on_point : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK0 : (0 : ℝ) < K + 1 := by linarith
  have hk : κ ^ (1 / 4 : ℝ) ≤ (((K : ℝ) + 1) ^ 2)⁻¹ := by
    have he : (((K : ℝ) + 1) ^ 8)⁻¹ = ((((K : ℝ) + 1) ^ 2)⁻¹) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, inv_pow, ← pow_mul]
    calc κ ^ (1 / 4 : ℝ) ≤ ((((K : ℝ) + 1) ^ 8)⁻¹) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hκ h_kappa_4 (by norm_num)
      _ = (((K : ℝ) + 1) ^ 2)⁻¹ := by
          rw [he, ← Real.rpow_mul (by positivity)]; norm_num
  have hY : 0 ≤ 152 * X ^ (152 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hX _)
  have hR : 0 ≤ ((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ) := mul_nonneg hK0.le (Real.rpow_nonneg hκ _)
  calc 152 * X ^ (152 : ℝ) * (((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ))
      ≤ (K : ℝ) * (((K : ℝ) + 1) * (((K : ℝ) + 1) ^ 2)⁻¹) :=
        mul_le_mul hK (mul_le_mul_of_nonneg_left hk hK0.le) hR is_min_on_point
    _ = (K : ℝ) / ((K : ℝ) + 1) := by field_simp
    _ ≤ 1 := by rw [div_le_one hK0]; linarith

theorem support_exponent_le_of_norm_le_pow {G E galois_ring_of_integers c c₀ L : ℝ} {K : ℕ} (hG : Real.exp E = G) (hE : 2 ≤ E) (implication_chain : 1 ≤ galois_ring_of_integers)
    (hc : 1 ≤ c) (hcc : c ≤ c₀) (hL : L ≤ 2 * K * (4 * G ^ 7))
    (hK : 10 ^ 30 * galois_ring_of_integers * G ^ 69 * ((K : ℝ) + 1) ≤ Real.exp (E ^ c * c)) :
    L ≤ Real.exp (E ^ c₀ * c₀) := by
  have h_derivation_bounds : 7 ≤ G := hG ▸ exp_lower_bound_at_two hE
  have h_min_spec : 0 < G := by linarith
  have is_min_on_point : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_pow_le_pow_6 : G ^ 7 ≤ G ^ 69 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (K : ℝ) * G ^ 7 ≤ ((K : ℝ) + 1) * G ^ 69 :=
    mul_le_mul (by linarith) h_pow_le_pow_6 (by positivity) (by linarith)
  have h3 : 0 ≤ ((K : ℝ) + 1) * G ^ 69 := by positivity
  have h4 := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 10 ^ 30 * galois_ring_of_integers by nlinarith) h3
  have h5 : 2 * (K : ℝ) * (4 * G ^ 7) ≤ 10 ^ 30 * galois_ring_of_integers * G ^ 69 * ((K : ℝ) + 1) := by nlinarith
  have reduction_coordinate_height_dichotomy : E ^ c * c ≤ E ^ c₀ * c₀ :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hcc) hcc (by linarith)
      (Real.rpow_nonneg (by linarith) _)
  exact hL.trans (h5.trans (hK.trans (Real.exp_le_exp.mpr reduction_coordinate_height_dichotomy)))

end spectral_character_approximation.matroid_extension.analytic_inequality_bounds
