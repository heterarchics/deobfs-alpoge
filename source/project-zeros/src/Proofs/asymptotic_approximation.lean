module

public import Proofs.parameter_construction_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem asymptotic_approximation_existence (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (η η' h Z : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h)
    (hη : 0 < η') (hη₁ : η' ≤ 1 / 50), x ^ (-a) ≤ η → η * x ^ (-7 : ℝ) ≤ η' → (K₁ : ℝ) * η' = Real.log x → x ≤ q₀ →
    (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ (construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).β ∧
      (construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).β ≤ h * x / (q₀ : ℝ) ^ 2 ∧
      ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) ≤ Z ∧
      Real.exp ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K * (construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).η) ≤ Z := by
  refine ⟨3, ?_⟩
  intro x hx η η' h Z q₀ K₁ hh hη hη₁ h_eta_prop isotropic hK₁ hxq one_point_weighted_sum_probabilistic_independence_bounds
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq3 : (3 : ℝ) ≤ q₀ := le_trans hx hxq
  have zero_character_bounded_denominator : (0 : ℝ) < q₀ := by linarith
  have norm_inv_two_rat_le_one : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
  have x_le_q_sq : x ≤ (q₀ : ℝ) ^ 2 := by nlinarith
  set A := Real.log ((q₀ : ℝ) ^ 2 / x) with ha_def_2
  have hA : 0 ≤ A := Real.log_nonneg ((one_le_div hx0).mpr x_le_q_sq)
  have h_exp_le_bound : Real.exp (-A) = x / (q₀ : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos norm_inv_two_rat_le_one hx0), inv_div]
  have h_log_q_sq : Real.log ((q₀ : ℝ) ^ 2) = A + Real.log x := by
    rw [ha_def_2, Real.log_div norm_inv_two_rat_le_one.ne' hx0.ne']; ring
  set has_unit_determinant_submatrix := ceil_log_q0sq_over_x_eta x η' q₀ with det_sub_def
  have le_ceil_bound_4 : A / η' ≤ (has_unit_determinant_submatrix : ℝ) := Nat.le_ceil _
  have h_ceil_lt_3 : (has_unit_determinant_submatrix : ℝ) < A / η' + 1 := Nat.ceil_lt_add_one (div_nonneg hA hη.le)
  have hlo : A ≤ (has_unit_determinant_submatrix : ℝ) * η' := (div_le_iff₀ hη).mp le_ceil_bound_4
  have hhi : (has_unit_determinant_submatrix : ℝ) * η' < A + η' := by
    have := mul_lt_mul_of_pos_right h_ceil_lt_3 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have eta_le_one : η' ≤ 1 := by linarith
  have hβ : (construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).β = h * Real.exp (-((has_unit_determinant_submatrix : ℝ) * η')) := rfl
  have hK : ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) = (has_unit_determinant_submatrix : ℝ) + K₁ := by
    show ((has_unit_determinant_submatrix + K₁ : ℕ) : ℝ) = _
    push_cast; ring
  have eta_bound_4 : (construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).η = η' := rfl
  have hS : ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η' ≤ Real.log ((q₀ : ℝ) ^ 2) + 1 := by
    rw [hK, add_mul, hK₁, h_log_q_sq]; linarith
  have h_log_inverse_eq : Real.log ((q₀ : ℝ) ^ 2) + 1 ≤ (q₀ : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos norm_inv_two_rat_le_one; linarith
  have h_shifted_arg_fin : 1 ≤ x ^ (a + 7) * η' := by
    have house_pow_le_pow_house : x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : a + 7 + (-a + -7) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η * x ^ (-7 : ℝ) :=
      mul_le_mul_of_nonneg_right h_eta_prop (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η' := le_trans h1 isotropic
    calc (1 : ℝ) = x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) := house_pow_le_pow_house.symm
      _ ≤ x ^ (a + 7) * η' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
  have h_val_pow_lt_one : x ^ (a + 7) ≤ x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxpos : 0 ≤ x ^ (a + 7) := Real.rpow_nonneg hx0.le _
  have h_x_le_shift : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have q_bracket_ne_zero : (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 10 := by
    have z_sub_x_ne_zero : (3 : ℝ) ≤ (q₀ : ℝ) ^ 8 := by
      calc (3 : ℝ) ≤ q₀ := hq3
        _ = (q₀ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q₀ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left z_sub_x_ne_zero norm_inv_two_rat_le_one.le
      _ = (q₀ : ℝ) ^ 10 := by ring
  have h_quadratic_eq : (q₀ : ℝ) ^ 10 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) h_x_le_shift) one_point_weighted_sum_probabilistic_independence_bounds
  have h_ratio_bound_6 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    rw [hβ]
    have hle : -(A + 1) ≤ -((has_unit_determinant_submatrix : ℝ) * η') := by linarith
    have : Real.exp (-(A + 1)) = x / (q₀ : ℝ) ^ 2 / Real.exp 1 := by
      rw [neg_add, Real.exp_add, h_exp_le_bound, Real.exp_neg, div_eq_mul_inv]
      ring
    calc h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) = h * Real.exp (-(A + 1)) := by
          rw [this]; field_simp
      _ ≤ h * Real.exp (-((has_unit_determinant_submatrix : ℝ) * η')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
  ·
    rw [hβ]
    have hle : -((has_unit_determinant_submatrix : ℝ) * η') ≤ -A := by linarith
    calc h * Real.exp (-((has_unit_determinant_submatrix : ℝ) * η')) ≤ h * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
      _ = h * x / (q₀ : ℝ) ^ 2 := by rw [h_exp_le_bound]; ring
  ·
    have hK0 : (0 : ℝ) ≤ ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) := Nat.cast_nonneg _
    calc ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ)
        ≤ ((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) * (x ^ (a + 7) * η') :=
          le_mul_of_one_le_right hK0 h_shifted_arg_fin
      _ = (((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η') * x ^ (a + 7) := by ring
      _ ≤ (q₀ : ℝ) ^ 2 * x ^ (a + 7) :=
          mul_le_mul_of_nonneg_right (le_trans hS h_log_inverse_eq) hxpos
      _ ≤ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) := by
          apply mul_le_mul (by nlinarith) h_val_pow_lt_one hxpos (by positivity)
      _ ≤ Z := one_point_weighted_sum_probabilistic_independence_bounds
  ·
    rw [eta_bound_4]
    calc Real.exp (((construct_parameters_exp_decay x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η')
        ≤ Real.exp (Real.log ((q₀ : ℝ) ^ 2) + 1) := Real.exp_le_exp.mpr hS
      _ = (q₀ : ℝ) ^ 2 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log norm_inv_two_rat_le_one]
      _ ≤ (q₀ : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_left h_ratio_bound_6 norm_inv_two_rat_le_one.le
      _ ≤ (q₀ : ℝ) ^ 10 := q_bracket_ne_zero
      _ ≤ Z := h_quadratic_eq

end spectral_character_approximation.independent_set_frobenius_density
