import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.elliptic_curve_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F

open elliptic_torsion_conjecture

namespace dimension_and_height_bounds

theorem dimension_bound_from_covering (n c κ k X d h : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k) (hX : 1 ≤ X)
    (moller_character_formula : 0 ≤ d) (hd : d ≤ k) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hh : h ≤ X * Real.log (6 * n))
    (hIE : n ≤ c * (d * (1 + h)) ^ κ) :
    n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  have hy : (6 : ℝ) ≤ 6 * n := by linarith
  have hy0 : (0 : ℝ) ≤ 6 * n := by linarith
  have h_log_nonneg_14 : 1 ≤ Real.log (6 * n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hε : (0 : ℝ) < 1 / (2 * κ) := by positivity
  have h_log_two_nonneg : Real.log (6 * n) ≤ 2 * κ * (6 * n) ^ (1 / (2 * κ)) := by
    have := Real.log_le_rpow_div hy0 hε
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  set r : ℝ := (6 * n) ^ (1 / (2 * κ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hy0 _
  have h1 : d * (1 + h) ≤ (4 * κ * k * X) * r := by
    have a1 : 1 + h ≤ 2 * (X * Real.log (6 * n)) := by nlinarith
    have a2 : 2 * (X * Real.log (6 * n)) ≤ 2 * (X * (2 * κ * r)) := by
      have := mul_le_mul_of_nonneg_left h_log_two_nonneg (by linarith : (0 : ℝ) ≤ X)
      linarith
    have a3 : 0 ≤ 2 * (X * (2 * κ * r)) := by positivity
    calc d * (1 + h) ≤ k * (2 * (X * (2 * κ * r))) :=
          mul_le_mul hd (a1.trans a2) (by linarith) (by linarith)
      _ = (4 * κ * k * X) * r := by ring
  have corollary_Q : 0 ≤ 4 * κ * k * X := by positivity
  have h2 : n ≤ c * ((4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ)) := by
    have e1 : ((4 * κ * k * X) * r) ^ κ = (4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow corollary_Q hr0, hr, ← Real.rpow_mul hy0]
      congr 2
      field_simp
    rw [← e1]
    refine hIE.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
  set P : ℝ := (4 * κ * k * X) ^ κ with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg corollary_Q _
  set s : ℝ := (6 * n) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy0 _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = 6 * n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have h3 : n ^ 2 ≤ (c * (P * s)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h4 : n * n ≤ (6 * c ^ 2 * P ^ 2) * n := by
    calc n * n = n ^ 2 := by ring
      _ ≤ (c * (P * s)) ^ 2 := h3
      _ = c ^ 2 * P ^ 2 * s ^ 2 := by ring
      _ = (6 * c ^ 2 * P ^ 2) * n := by rw [pfaffian_as_determinant_of_submatrix]; ring
  have h5 : n ≤ 6 * c ^ 2 * P ^ 2 := le_of_mul_le_mul_right h4 (by linarith)
  have reduction_coordinate_height_dichotomy : P ^ 2 = (4 * κ * k * X) ^ (2 * κ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul corollary_Q]; congr 1; push_cast; ring
  have h7 : (4 * κ * k * X) ^ (2 * κ) ≤ (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
    refine Real.rpow_le_rpow corollary_Q ?_ (by linarith)
    have : 0 ≤ 2 * κ * X * k := by positivity
    nlinarith
  calc n ≤ 6 * c ^ 2 * P ^ 2 := h5
    _ ≤ _ := by rw [reduction_coordinate_height_dichotomy]; exact mul_le_mul_of_nonneg_left h7 (by positivity)

theorem abs_log_height_nonneg {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ weighted_sum_sieve_parameters_and_approximation t := by
  unfold weighted_sum_sieve_parameters_and_approximation NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) := IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem dim_le_sin_product_half_width {A : ℝ} (hA : 1 ≤ A) (B d : ℕ) : (d : ℝ) ≤ (power_bound_property A B d : ℝ) := by
  unfold power_bound_property
  refine le_trans ?_ (Nat.le_ceil _)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : 6 * (d : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := le_self_pow₀ reduction_coordinate_height_dichotomy (by omega)
  nlinarith

end dimension_and_height_bounds

open dimension_and_height_bounds in
theorem main_result_alias_elliptic_curve_torsion_height_bounds : elliptic_torsion_conjecture.F.surjectivity_from_section := by
  intro h0 A B c κ hA hU hc hκ hIE K _ _ W _ N h_span_insert hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have pow_bound_lower : (1024 : ℝ) ≤ (power_bound_property A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast explicit_bound_at_least_1024 hA B hd
  have hdk := dim_le_sin_product_half_width hA B (Module.finrank ℚ K)
  have h_level_bound_2 := hIE K W N h_span_insert hS
  have h_val_bound_10 := h0 A B hA hU K W N hS
  generalize matrix_right_inverse = e at h_val_bound_10 ⊢
  set k : ℝ := (power_bound_property A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have house_pow_le_pow_house : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [house_pow_le_pow_house]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_val_bound_10 with h1 | h2
  · have h_coeff_eq_15 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have one_point_weighted_sum_probabilistic_independence_bounds : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have sum_bounded_by_next_growth : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans sum_bounded_by_next_growth
    have jac_det_field : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans one_point_weighted_sum_probabilistic_independence_bounds
    have hZ2 := Real.self_le_rpow_of_one_le jac_det_field (by linarith : (1 : ℝ) ≤ 2 * κ)
    have norm_inv_two_complex_le_one : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ weighted_sum_sieve_parameters_and_approximation W.j := abs_log_height_nonneg _
    exact dimension_bound_from_covering N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk height_bound_with_discriminant_height_and_lattice_definitions h2 h_level_bound_2


end elliptic_torsion_conjecture.F
