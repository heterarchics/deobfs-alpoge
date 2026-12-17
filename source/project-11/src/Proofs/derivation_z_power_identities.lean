import Proofs.transcendental_derivation_data
import Proofs.valuation_frobenius_coefficients

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

private theorem derivation_z_pow_identity {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]
    (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem derivation_cross_term_identity {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := derivation_z_pow_identity D hz hD n
  have h2 := derivation_z_pow_identity D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem valuation_derivative_bound_house_gauss_norm_bounds_3 : valuation_derivative_bound_house_gauss_norm_bounds_2 := by
  intro Ω _ _ C v b e j w boolean_component_weight hw
  have : valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω := v
  have h_matrix_identity : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := multivariate_polynomial_homogeneous.valuation_trace_derivations.dual_derivation algebraic_closure_Q_galois_stabilizer_arithmetic z
  have hzs := multivariate_polynomial_homogeneous.valuation_trace_derivations.unit_of_regular_function_is_smooth P
  have hDz : D z = 1 := multivariate_polynomial_homogeneous.valuation_trace_derivations.derivation_at_smooth_point_evaluates_to_one hzs
  have norm_nonneg_z : z ≠ 0 := P.valuation_uniformizer_properties.2.2
  have h_val_bound : v.1 z = exp (-1 : ℤ) := P.valuation_uniformizer_properties.1
  have v_pow_z_eq_exp_neg : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, h_val_bound, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b with h_def_x
  set c := C.d z
  have h_finrank_bound_2 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [multivariate_polynomial_homogeneous.valuation_trace_derivations.derivation_decomposition_at_smooth_point hzs C.d]
    rfl
  have rep_zero_witness : D x = D C.t := by
    rw [h_def_x, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [rep_zero_witness, ← h_finrank_bound_2, C.d_t_eq_one]
  have hvx : v.1 x = exp (-(e : ℤ)) := boolean_component_weight.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have h_submodule_eq_one : P.to_fin_conversion x = e := by
    rw [valuation_derivation_degree.V.place_type_measure_minkowski_constructions.to_fin_conversion, h_matrix_identity, hvx, log_exp, neg_neg]
  have hn : ((P.to_fin_conversion x : ℤ) : algebraic_closure_Q_galois_stabilizer_arithmetic) ≠ 0 := by
    rw [h_submodule_eq_one]; exact_mod_cast boolean_component_weight.1.ne'
  obtain ⟨h_zero_2, h_val_eq⟩ := multivariate_polynomial_homogeneous.valuation_trace_derivations.valuation_shift_nonzero_and_val P hx0 hn
  have h_v_eval : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← h_matrix_identity, P.v_as_polynomial_in_V h_zero_2, h_val_eq, h_submodule_eq_one, neg_sub]
  obtain ⟨w₁, h_w1_exists, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, v_pow_z_eq_exp_neg, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ norm_nonneg_z, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, h_x_one, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, v_pow_z_eq_exp_neg, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ norm_nonneg_z, neg_add_cancel, zpow_zero, mul_one]
  have h_residue_valuation_le_one : v.1 (D w₁) ≤ 1 := multivariate_polynomial_homogeneous.valuation_trace_derivations.residue_valuation_le_one P h_w1_exists.le
  have h_valuation_le_one : v.1 (D x₁) ≤ 1 := multivariate_polynomial_homogeneous.valuation_trace_derivations.residue_valuation_le_one P h_x_one.le
  set E := (e : Ω) * x * D w - j * w * D x with h_etale_chart_2
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := derivation_cross_term_identity D norm_nonneg_z hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [h_etale_chart_2, hww, hxx, this]

  have h_theta_transformations : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, v_pow_z_eq_exp_neg, v_pow_z_eq_exp_neg, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, h_x_one, mul_one, ← map_natCast (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω)]
      exact mul_le_one' (valuation_derivation_degree.V.valuation_unit_bound_valuation_derivation_degree P _) h_residue_valuation_le_one
    · rw [map_mul, map_mul, h_w1_exists, mul_one, ← map_intCast (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω)]
      exact mul_le_one' (valuation_derivation_degree.V.valuation_unit_bound_valuation_derivation_degree P _) h_valuation_le_one
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [h_finrank_bound_2, h_etale_chart_2]
    linear_combination (↑e * x * D w) * hc
  have H_product_rule : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← h_v_eval, ← map_mul, hgoal]
    exact h_theta_transformations
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans H_product_rule
  rw [← exp_add, exp_le_exp] at this
  omega

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
