module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_4

open MeasureTheory

private lemma weierstrass_f_cubic_expansion (W : WeierstrassCurve ℝ) (x : ℝ) :
    weierstrass_cubic_polynomial W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [weierstrass_cubic_polynomial, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma max_c4_c6_positive (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have reduction_coordinate_height_dichotomy : W.c₆ ≠ 0 := by
      intro reduction_coordinate_height_dichotomy
      apply hΔ
      have h := W.c_relation
      rw [h4, reduction_coordinate_height_dichotomy] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma weierstrass_f_bounded_on_interval (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (reduction_coordinate_height_dichotomy : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < weierstrass_cubic_polynomial W x ∧ weierstrass_cubic_polynomial W x ≤ 36 * s ^ 6 := by
  rw [weierstrass_f_cubic_expansion]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have pfaffian_as_determinant_of_submatrix : 0 < s ^ 2 := by positivity
  have h_log_height_nonneg_2 : 0 < X := lt_of_lt_of_le pfaffian_as_determinant_of_submatrix hX1
  have h_c_sq_bound : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos h_log_height_nonneg_2]
    exact mul_le_mul h4 hX2 h_log_height_nonneg_2.le (by positivity)
  have abs_le_deq := abs_le.1 h_c_sq_bound
  have abs_le_bound := abs_le.1 reduction_coordinate_height_dichotomy
  have s_cubed_cubed_le_x_cubed : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ pfaffian_as_determinant_of_submatrix.le hX1 3
  have h_cube_le : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ h_log_height_nonneg_2.le hX2 3
  have h_dual_pair : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem integrability_implies_height_lower_bound_result : integrability_implies_height_lower_bound := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have m_pos_x : 0 < M := max_c4_c6_positive W hΔ
  set s := M ^ (1 / 12 : ℝ) with h_sigma_over_sqrt_m
  have hs : 0 < s := Real.rpow_pos_of_pos m_pos_x _
  have h_mem_divisor_ideal_prod : s ^ 12 = M := by
    rw [h_sigma_over_sqrt_m, ← Real.rpow_natCast, ← Real.rpow_mul m_pos_x.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg m_pos_x.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, h_mem_divisor_ideal_prod]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have reduction_coordinate_height_dichotomy : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, h_mem_divisor_ideal_prod, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < weierstrass_cubic_polynomial W x} := fun x hx =>
    (weierstrass_f_bounded_on_interval W hs h4 reduction_coordinate_height_dichotomy hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(weierstrass_cubic_polynomial W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := weierstrass_f_bounded_on_interval W hs h4 reduction_coordinate_height_dichotomy hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have ideal_restriction_norm_bound : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(weierstrass_cubic_polynomial W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(weierstrass_cubic_polynomial W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < weierstrass_cubic_polynomial W x}, (√(weierstrass_cubic_polynomial W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [real_archimedean_height_factor, hneg]
  have v_le_bound_expr : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [v_le_bound_expr]
  linarith

end valuation_height_bounds_4
