module
public import Proofs.lang_height_conjecture

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology WeierstrassCurve

private theorem height_bounded_by_isomorphism (hA : height_shift_bounded)
    {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := hA a b ha
  refine ⟨C, fun Q ↦ ?_⟩
  match Q with
  | 0 =>
    have h0 : ∀ V : WeierstrassCurve ℚ, (0 : V.toAffine.Point).naiveHeight = 0 := fun V ↦ by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
      simp
    rw [map_zero, h0, h0, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hC 0)
  | .some x y h =>
    obtain ⟨y', h', hxy⟩ := he x y h
    rw [hxy, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    simpa using hC x

private theorem naive_height_invariance_under_map (hL : canonical_height_convergence) (hA : height_shift_bounded)
    {W : WeierstrassCurve ℚ} {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    (e : W.toAffine.Point ≃+ elliptic_curve_points_type A B) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (weierstrass_curve_from_int A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    canonical_height_valuation_height_bounds_5_2 P = canonical_height_valuation_height_bounds_5_3 (e P) := by
  obtain ⟨C, hC⟩ := height_bounded_by_isomorphism hA e ha he
  have hlim := hL A B hD (e P)
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_geom_sum : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_geom_sum
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  have hP : Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (𝓝 (canonical_height_valuation_height_bounds_5_3 (e P))) := by
    simpa using hlim.sub hdiff
  exact hP.limUnder_eq

private theorem log_discriminant_bound_valuation_height_bounds_5_3 {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) :
    Real.log |(elliptic_curve_discriminant A B : ℝ)| ≤ Real.log 31 + log_height_bound_valuation_height_bounds_5_3 A B := by
  have hpos : (0 : ℝ) < |(elliptic_curve_discriminant A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have omega1_relation : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : (|A| : ℝ) ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hbound : |(elliptic_curve_discriminant A B : ℝ)| ≤ 31 * M := by
    simp only [elliptic_curve_discriminant, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num [Int.cast_abs]
      _ ≤ 31 * M := by linarith
  calc Real.log |(elliptic_curve_discriminant A B : ℝ)| ≤ Real.log (31 * M) := Real.log_le_log hpos hbound
    _ = Real.log 31 + log_height_bound_valuation_height_bounds_5_3 A B := by
        rw [Real.log_mul (by norm_num) omega1_relation.ne']
        rfl

private theorem log_two_le (A B : ℤ) : Real.log 2 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

theorem combined_height_bound_implication_valuation_height_bounds_5_3 : combined_height_bound_implication_valuation_height_bounds_5_2 := by
  intro h_intro_var_30 h_transfer_property h_approx_degree_bound h_periodic_affine
  obtain ⟨c, hc, hLc⟩ := h_intro_var_30
  obtain ⟨C₀, hC₀⟩ := h_transfer_property
  set K : ℝ := Real.log 31 + max C₀ 0
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := add_nonneg (Real.log_nonneg (by norm_num)) (le_max_right _ _)
  set D : ℝ := 1 + K / Real.log 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨c / D, div_pos hc hD0, fun W hΔ exists_orthogonal_nilpotent_element P hP ↦ ?_⟩
  obtain ⟨A, B, hdisc, h_main_bound_2, h_nilpotent_exists, e, a, b, ha, he⟩ := hC₀ W hΔ exists_orthogonal_nilpotent_element
  rw [naive_height_invariance_under_map h_approx_degree_bound.1 h_periodic_affine hdisc e ha he P]
  have hnt : ¬ IsOfFinAddOrder (e P) := by
    intro h
    apply hP
    simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
  have ideal_restriction_norm_bound := hLc A B hdisc h_main_bound_2 (e P) hnt
  have left_kernel_of_one_minus_eps := log_two_le A B
  have j_squared_eq_neg_one : 0 < log_height_bound_valuation_height_bounds_5_3 A B := h_log_two_nonneg.trans_le left_kernel_of_one_minus_eps
  have poly_eval_bound : Real.log |(W.Δ : ℝ)| ≤ D * log_height_bound_valuation_height_bounds_5_3 A B := by
    have h1 := log_discriminant_bound_valuation_height_bounds_5_3 hdisc
    have h2 : K ≤ K / Real.log 2 * log_height_bound_valuation_height_bounds_5_3 A B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_log_two_nonneg]
      exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hK0
    have h3 : C₀ ≤ max C₀ 0 := le_max_left _ _
    rw [hD]
    nlinarith
  calc c / D * Real.log |(W.Δ : ℝ)| ≤ c / D * (D * log_height_bound_valuation_height_bounds_5_3 A B) :=
        mul_le_mul_of_nonneg_left poly_eval_bound (div_pos hc hD0).le
    _ = c * log_height_bound_valuation_height_bounds_5_3 A B := by field_simp
    _ ≤ canonical_height_valuation_height_bounds_5_3 (e P) := ideal_restriction_norm_bound

end valuation_height_bounds_4
