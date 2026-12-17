import Proofs.effective_degree_bounds
import Proofs.effective_height_bound

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds Height Module

theorem divisibility_bound_for_multiples {g N : ℕ} (hN : 2 * def_factorial_power_bound g ≤ N) (h₄ : 4 ∣ N) :
    height_bound_property_matrix_quadratic_forms_3 g N (auxiliary_nat_function_g_N_def g N) := by
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, cubic_growth_dominance, s, n, hX⟩ :=
    existence_of_structured_family_matrix_quadratic_forms hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := exists_injective_map_nonvanishing theta_function_multiplicative_recurrence theta_series_nonvanishing_entry hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, shifted_momentum Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := determinant_proportionality_factor (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, frame_derivative_formula⟩ :=
    roots_of_unity_descent i (n := 2 * N ^ 2) (by positivity) (phase_is_root_of_unity (g := g) (M := N))
  have card : Fintype.card (pair_of_fin_functions (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.log_height_upper_bound_matrix_quadratic_forms_5 hA (decay χ hχ) cubic_growth_dominance (by
    exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : gauss_sum_shifted Ω (scale_lattice_point b) = α * i (y b) := congrFun hy b
      simp only [auxiliary_function_symm h.1, e, Pi.smul_apply, Function.comp_apply, map_mul,
        hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul,
        map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, auxiliary_function_symm h.1]
      exact mul_ne_zero (complex_exp_never_zero _) (ne o)
  rw [logHeight_pow, log_height_scaling_matrix_quadratic_forms f frame_derivative_formula, log_height_scaling_matrix_quadratic_forms f frame_derivative_formula,
    log_height_scaling_matrix_quadratic_forms f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => frame_derivative_formula v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  unfold auxiliary_nat_function_g_N_def
  generalize auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (complex_bound_g_N g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne',
    mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 reduction_coordinate_height_dichotomy]

end matrix_quadratic_forms
