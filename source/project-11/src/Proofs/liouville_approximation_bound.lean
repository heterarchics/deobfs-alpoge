import Proofs.diophantine_auxiliary_bounds
import Proofs.liouville_type_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 MvPolynomial

theorem log_product_upper_bound_liouville_witt_cardinality {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have finrank_pos_2 : (0 : ℝ) < d := by exact_mod_cast hd
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_pow_pos_3 : 0 < L := by linarith
  have h_r_nonneg : 0 < L + 1 := by linarith
  have h_log_discr : 0 ≤ Real.log L := Real.log_nonneg hL
  have log_le_id_2 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos finrank_pos_2
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_log_pow_eq : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log h_r_nonneg h2
    rw [Real.log_mul two_ne_zero h_pow_pos_3.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos finrank_pos_2 h_pow_pos_3).ne' (pow_ne_zero _ h_r_nonneg.ne'),
    Real.log_mul finrank_pos_2.ne' h_pow_pos_3.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left h_log_pow_eq finrank_pos_2.le, mul_le_mul_of_nonneg_right moller_column_decomposition h_log_discr]

theorem exists_coprime_representative (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, co_intertwining, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have h_y_ne_zero : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', h_y_ne_zero, ?_, Int.isCoprime_iff_gcd_eq_one.mpr co_intertwining, ?_⟩
  · nlinarith
  · have h_g_le_n_2 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast h_y_ne_zero.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem log_bound_implies_power_le {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem log_bound_implies_power_lt {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem liouville_type_lower_bound {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h_main_bound_2 : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (complexification_and_tensor_lift f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d) < |α - x /
            y|) :
    diophantine_approximation_bound_diophantine_approximation_bounds_3_2 d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy nonvanishing_log_representation
  have y_le_p : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 :=
      homogenization_diophantine_bounds.homogenize_nonvanishing hfd hd hirr x y hy.ne'
  have complexification_tensor_lift : 1 ≤ complexification_and_tensor_lift f := by
    rw [← homogenization_diophantine_bounds.homogenize_natDegree d f]
    apply homogenization_diophantine_bounds.full_reduction_construction_lower_bound
    intro h
    apply hF0
    rw [h]
    simp [eval_two_var]
  have h_log_discr : 0 ≤ Real.log (complexification_and_tensor_lift f) := Real.log_nonneg complexification_tensor_lift
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set alternating_form_structure := 1 + Real.log (complexification_and_tensor_lift f) with h_analytic_on_ball
  have h_form_ge_one : 1 ≤ alternating_form_structure := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have analytic_approx : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have h_ramification_tower : e * T = 1 := by
    rw [he]
    field_simp
  have orbit_separation : 0 ≤ C * alternating_form_structure := mul_nonneg hC (by linarith)
  have h_det_norm_lower_bound : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * alternating_form_structure ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) orbit_separation]
  have h_vanishing_3 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * alternating_form_structure ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left h_det_norm_lower_bound he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * alternating_form_structure
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * alternating_form_structure) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * alternating_form_structure) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * alternating_form_structure * (e * T) by ring, h_ramification_tower, mul_one]
      _ ≤ e * Real.log y := this
  have log_height_eq : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have abs_norm_pos_2 : 0 < (d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d := by
    have : (0 : ℝ) < complexification_and_tensor_lift f + 1 := by linarith
    have : (0 : ℝ) < complexification_and_tensor_lift f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have log_k_nonneg : Real.log ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d) ≤ 2 * d * alternating_form_structure :=
    log_product_upper_bound_liouville_witt_cardinality (by omega) complexification_tensor_lift
  obtain ⟨x', y', h_y_ne_zero, h_y'_prop, co_intertwining, heq⟩ := exists_coprime_representative x hy
  have h_y_prime_pos : (0 : ℝ) < y' := by exact_mod_cast h_y_ne_zero
  have h_y_ge_one : (1 : ℝ) ≤ y' := by exact_mod_cast h_y_ne_zero
  have h_log_le_2 : Real.log y' ≤ Real.log y := Real.log_le_log h_y_prime_pos (by exact_mod_cast h_y'_prop)
  have h_log_nonneg : 0 ≤ Real.log y' := Real.log_nonneg h_y_ge_one
  rw [heq] at h1 ⊢
  by_cases p_j_eq_two_false : 3 ≤ d ∧ C * alternating_form_structure ≤ Real.log y'
  · have hR := h_main_bound_2 p_j_eq_two_false.1 f hfd hirr α hα x' y' h_y_ne_zero co_intertwining h1 p_j_eq_two_false.2
    refine lt_of_le_of_lt ?_ hR
    have b_pos_x : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d) := by
      positivity
    apply log_bound_implies_power_le y_le_p b_pos_x
    rw [Real.log_div (Real.rpow_pos_of_pos h_y_prime_pos _).ne' abs_norm_pos_2.ne', Real.log_rpow h_y_prime_pos]
    have hd_one_one : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [hd_one_one]
    have hK' : Real.log ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ alternating_form_structure)]
    linarith [mul_le_mul_of_nonneg_left h_log_le_2 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := liouville_lower_bound hfd hd hirr hα h_y_ne_zero h1
    refine lt_of_lt_of_le ?_ hL
    have b_pos_x : 0 < 1 / ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply log_bound_implies_power_lt y_le_p b_pos_x
    rw [one_div, Real.log_inv, Real.log_mul abs_norm_pos_2.ne' (pow_pos h_y_prime_pos d).ne', Real.log_pow]
    by_cases h_poly_expr : 3 ≤ d
    · have hlt : Real.log y' < C * alternating_form_structure := by
        by_contra hc
        exact p_j_eq_two_false ⟨h_poly_expr, not_lt.mp hc⟩
      have moller_character_formula : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * alternating_form_structure) := mul_lt_mul_of_pos_left hlt moller_character_formula
      have hB : (d : ℝ) * (C * alternating_form_structure) + 2 * d * alternating_form_structure ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have pow_k_eq_16 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left analytic_approx (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) orbit_separation,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ alternating_form_structure)]
      have h_log_nonneg_11 : 0 ≤ e * Real.log y := mul_nonneg he0.le log_height_eq
      linarith
    · have modular_difference_expression_derivative : d = 2 := by omega
      subst modular_difference_expression_derivative
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at h_vanishing_3 log_k_nonneg hA ⊢
      linarith

theorem admissible_filtration_liouville_bound {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : admissible_with_bound adm C)
    {d t : ℕ} (hK : adm (aux_param_d_t d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (aux_param_d_t d t) d (aux_param_t t) : ℝ) * (1 + Real.log (complexification_and_tensor_lift f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d) < |α - x / y|
        := by
  have y_le_p : (0 : ℝ) < y := by exact_mod_cast hy
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h_poly_expr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have beta_eq_sum : 1 / (((aux_param_t t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((aux_param_t t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold aux_param_t; push_cast; ring]
  have h_inv_bound : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_frac_bound_2 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have diophantine_approximation_property_holds_integral_extension_auto : 1 / (((aux_param_t t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [beta_eq_sum]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((aux_param_t t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [beta_eq_sum]
    field_simp
    ring
  have hn : 2 ≤ aux_param_d_t d t := by
    unfold aux_param_d_t
    omega
  have hF0 : eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 :=
      homogenization_diophantine_bounds.homogenize_nonvanishing hfd (by omega) hirr x y
      hy.ne'
  have complexification_tensor_lift : 1 ≤ complexification_and_tensor_lift f := by
    rw [← homogenization_diophantine_bounds.homogenize_natDegree d f]
    apply homogenization_diophantine_bounds.full_reduction_construction_lower_bound
    intro h
    apply hF0
    rw [h]
    simp [eval_two_var]
  have hM : (y : ℝ) ≤ max_abs_int_pair x y := by
    unfold max_abs_int_pair
    rw [abs_of_pos y_le_p]
    exact le_max_right _ _
  have hMp : 0 < max_abs_int_pair x y := lt_of_lt_of_le y_le_p hM
  have h_nilpotent_2 : (C (aux_param_d_t d t) d (aux_param_t t) : ℝ) * (1 + Real.log (poly_coefficient_norm (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3
      d f))) ≤
      Real.log (max_abs_int_pair x y) := by
    rw [homogenization_diophantine_bounds.homogenize_natDegree]
    exact hY.trans (Real.log_le_log y_le_p hM)
  have ideal_restriction_norm_bound := hC (aux_param_d_t d t) d (aux_param_t t) hn hd _ hK diophantine_approximation_property_holds_integral_extension_auto (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f)
    ⟨homogenization_diophantine_bounds.homogenization_is_homogeneous_homogenization_diophantine_bounds hfd.le,
        homogenization_diophantine_bounds.homogenization_squarefree_of_irreducible hfd hirr⟩ x y hxy hF0 h_nilpotent_2
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((aux_param_t t : ℕ) : ℝ) + 1) with h_e_def_2
  have h_e_eq_zero : 0 ≤ E := by
    rw [h_e_def_2]
    linarith
  have h_point_map_additive : (0 : ℝ) < |((eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have approx_eigen_valuation : max_abs_int_pair x y ^ E < |((eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log h_point_map_additive]
    apply Real.exp_lt_exp.mpr
    linarith [ideal_restriction_norm_bound]
  have primitive_recursive_primitive_recursive_approximation_3 : (y : ℝ) ^ E < |((eval_two_var (homogenization_diophantine_bounds.homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow y_le_p.le hM h_e_eq_zero) approx_eigen_valuation
  have bound_monotone_exponent := liouville_type_inequality hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add y_le_p, ← hsum, h_e_def_2]
    congr 1
    ring
  have finrank_pos_2 : (0 : ℝ) < d := by linarith
  have abs_norm_pos_2 : 0 < (d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d := by
    have : (0 : ℝ) < complexification_and_tensor_lift f + 1 := by linarith
    have : (0 : ℝ) < complexification_and_tensor_lift f := by linarith
    positivity
  rw [div_lt_iff₀ abs_norm_pos_2]
  have log_bound : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le primitive_recursive_primitive_recursive_approximation_3 bound_monotone_exponent
  have := lt_of_mul_lt_mul_left log_bound (pow_nonneg y_le_p.le d)
  linarith


theorem admissibility_of_filtration {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : height_condition_kappa_alt (aux_param_d_t d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold height_condition_kappa_alt
  have analytic_approx : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have valuation_subring_integral_2 : (t : ℝ) + 1 ≠ 0 := by linarith
  have h_delta_nonneg : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_frac_bound : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at h_delta_nonneg h_frac_bound ⊢
  have h_nonneg_expression : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have zero_character_bounded_denominator : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_deriv_on_ratfunc : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have linear_bound_sq : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [linear_bound_sq, le_div_iff₀ (by positivity)]
    nlinarith
  have exp_nilpotent_intertiner : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have e2_intertwining : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_abs_m_eq : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have pm_intertwining : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ zero_character_bounded_denominator exp_nilpotent_intertiner _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_abs_m_eq]; linarith)
      _ ≤ 1 / 2 := e2_intertwining
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : aux_param_d_t d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold aux_param_d_t
    ring
  have hpn : (1 - x) ^ aux_param_d_t d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ aux_param_d_t d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one zero_character_bounded_denominator (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg zero_character_bounded_denominator _) pm_intertwining _
  have moller_column_decomposition : (d : ℝ) * (1 - x) ^ aux_param_d_t d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ aux_param_d_t d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ aux_param_d_t d t * (1 - x) ^ aux_param_d_t d t)
      = ((2 + δ) ^ 2) ^ aux_param_d_t d t * ((d : ℝ) * (1 - x) ^ aux_param_d_t d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ aux_param_d_t d t * 1 := mul_le_mul_of_nonneg_left moller_column_decomposition (by positivity)
    _ = ((2 + δ) ^ 2) ^ aux_param_d_t d t := mul_one _

theorem main_result_22 : final_conjecture := by
  intro C hC d t hd
  have h := liouville_type_lower_bound (t := t) hd (C := (C (aux_param_d_t d t) d (aux_param_t t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun h_poly_expr _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      admissible_filtration_liouville_bound (adm := height_condition_kappa_alt) hC (admissibility_of_filtration (by omega) t) h_poly_expr hfd hirr hα hy hxy h1 hY)
  unfold aux_bound_C
  push_cast
  exact h

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
