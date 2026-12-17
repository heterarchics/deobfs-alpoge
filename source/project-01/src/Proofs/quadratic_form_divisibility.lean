import Proofs.auxiliary_growth_bounds

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations multivariable_power_series_bounds Height Module

open private lift_roots_of_unity_to_number_field log_height_scaling_under_embedding from Proofs.roots_unity_height_bound

theorem divisibility_bound_matrix_quadratic_forms {g N : ℕ} (hN : 2 * def_factorial_power_bound g ≤ N) (h₄ : 4 ∣ N) : height_inequality_property_matrix_quadratic_forms g N (auxiliary_nat_function_g_N_def g N) := by
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, cubic_growth_dominance, s, n, hX⟩ :=
    existence_system_sym2_direct_sum hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, affine_transform Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := gaussian_sum_product_formula (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, ratio_le_sum_cross⟩ :=
    lift_roots_of_unity_to_number_field i (n := 2 * N ^ 2) (by positivity) (root_of_unity_order_bound_matrix_quadratic_forms (g := g) (M := N))
  have card : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.log_height_quadratic_bound hA (decay χ hχ) cubic_growth_dominance (by exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = α * i (y b) := congrFun hy b
      simp only [twisted_eval_symmetric_case h.1, e, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul, map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, twisted_eval_symmetric_case h.1]
      exact mul_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _) (ne o)
  rw [logHeight_pow, log_height_scaling_under_embedding f ratio_le_sum_cross, log_height_scaling_under_embedding f ratio_le_sum_cross,
    log_height_scaling_under_embedding f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => ratio_le_sum_cross v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  unfold auxiliary_nat_function_g_N_def
  generalize auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (complexity_bound_gN g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne', mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 reduction_coordinate_height_dichotomy]

end matrix_quadratic_forms_2
