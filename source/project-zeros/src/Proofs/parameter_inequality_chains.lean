module
public import Proofs.field_valuation_data

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains

theorem parameter_inequality_chain_field_bound_chains {T β Y d supported_by_K_only : ℝ} {n R a cH aH shifted_val_difference integral_valuation_lift c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (moller_column_decomposition : 1 ≤ d) (hd : d ≤ T) (h_supported_by_k_2 : 1 ≤ supported_by_K_only) (supported_by_k_3 : supported_by_K_only ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (beta_le_y : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (h_sep : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * integral_valuation_lift + 5) (hom_component_ne_zero : aH = a * cH) (iterated_deriv_eq : shifted_val_difference = aH + a + 200) (h_divisibility_2 : 2 ≤ integral_valuation_lift)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * integral_valuation_lift))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * integral_valuation_lift))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * integral_valuation_lift))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * supported_by_K_only * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ shifted_val_difference ∧
    (50 * supported_by_K_only * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ shifted_val_difference ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * integral_valuation_lift))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * integral_valuation_lift))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_cd_positive : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos valuation_subring_integral k
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  have iterated_tower_bounds_2 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) valuation_subring_integral.le]
  have ha0 : a ≠ 0 := by omega
  have last_component_8 : T ^ a = T ^ (20 * integral_valuation_lift) * T ^ 5 := by rw [ha, pow_add]
  have fourier_parity : (100 : ℝ) ≤ T ^ (20 * integral_valuation_lift) := hT.trans (le_self_pow₀ analytic_approx (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd moller_character_formula (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) moller_character_formula
  have lam_pow_bound : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT iterated_tower_bounds_2 (by norm_num) valuation_subring_integral.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (h_cd_positive 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd moller_character_formula (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * integral_valuation_lift))⁻¹ := by
    rw [last_component_8, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * integral_valuation_lift))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * integral_valuation_lift))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * integral_valuation_lift))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (h_cd_positive 5)).2 lam_pow_bound) (inv_nonneg.2 (h_cd_positive _).le)
      _ = (T ^ (20 * integral_valuation_lift))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (h_cd_positive a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * integral_valuation_lift))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * integral_valuation_lift))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * integral_valuation_lift))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) fourier_parity
    linarith [h4, hX, hE]
  have beta_ne_zero : 0 < β := by linarith
  have beta_in_t : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have h_product_pos : 0 < β * T := by linarith
  have pow_le_pow_scaled : T ≤ β * T := le_mul_of_one_le_left valuation_subring_integral.le hβ
  have h_pow : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (h_cd_positive a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg beta_ne_zero.le (h_cd_positive a).le) h_pow _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hom_component_ne_zero]; congr 1
  have h_min_spec : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos beta_ne_zero (h_cd_positive a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ valuation_subring_integral.le pow_le_pow_scaled a) (h_cd_positive a).le (pow_pos h_product_pos _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ beta_in_t (by omega)
        _ ≤ Y := beta_le_y
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos h_min_spec (h_cd_positive a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := h_sep
      _ ≤ T ^ 20 := le_self_pow₀ analytic_approx (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ shifted_val_difference := by
    intro Q h_log_height_nonneg_2 hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ valuation_subring_integral.le pow_le_pow_scaled 200)) hG h_min_spec.le (pow_pos h_product_pos _).le
      _ = (β * T) ^ shifted_val_difference := by rw [← pow_add, iterated_deriv_eq]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * supported_by_K_only * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * supported_by_K_only * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left supported_by_k_3 (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (h_cd_positive 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (h_cd_positive 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * supported_by_K_only * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (h_cd_positive 20).le
  have reduction_coordinate_height_dichotomy : 50 * supported_by_K_only * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ shifted_val_difference :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ analytic_approx (by norm_num)))
  have h7 : (50 * supported_by_K_only * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ shifted_val_difference := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * supported_by_K_only * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have z_sub_x_ne_zero : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have h_has_fderiv_2 : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd moller_character_formula (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_has_fderiv_2 (by norm_num)) (h_cd_positive 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (h_cd_positive 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ analytic_approx (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (h_cd_positive a)).2 hnum
  have h_sub_ne_zero : 100 * d ^ 2 * (T ^ (20 * integral_valuation_lift))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (h_cd_positive 10).le
    have modular_difference_expression_derivative : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
    have h_pow_split_2 : T ^ 15 ≤ T ^ (20 * integral_valuation_lift) := pow_le_pow_right₀ analytic_approx (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * integral_valuation_lift))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * integral_valuation_lift) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (h_cd_positive _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right modular_difference_expression_derivative (h_cd_positive 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (h_cd_positive 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * integral_valuation_lift) := by rw [one_mul]; exact h_pow_split_2
  have eval_sum_result : (T ^ (20 * integral_valuation_lift))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (h_cd_positive _) (pow_le_pow_right₀ analytic_approx (by omega))
  exact ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
