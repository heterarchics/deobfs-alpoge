module
public import Proofs.valuation_height_conjectures
import Proofs.minimal_form_existence
import Proofs.scaled_curve_transform
import Proofs.height_shift_linear_bound

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology WeierstrassCurve

private lemma variable_change_to_standard_form_valuation_height_bounds_5_3 (W : WeierstrassCurve ℚ) {u : ℚ} (hu : u ≠ 0)
    {A B : ℤ} (hA : -27 * W.c₄ = u ^ 4 * A) (hB : -54 * W.c₆ = u ^ 6 * B) :
    ∃ C : VariableChange ℚ, C • W = weierstrass_curve_from_int A B := by
  have reduction_coordinate_height_dichotomy : u / 6 ≠ 0 := div_ne_zero hu (by norm_num)
  refine ⟨⟨Units.mk0 (u / 6) reduction_coordinate_height_dichotomy, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩, ?_⟩
  have hc₄ : W.c₄ = -(u ^ 4 * A) / 27 := by linear_combination (-1 / 27 : ℚ) * hA
  have c6_ne_zero : W.c₆ = -(u ^ 6 * B) / 54 := by linear_combination (-1 / 54 : ℚ) * hB
  have e₄ : W.a₄ - -W.a₁ / 2 * W.a₃ + 2 * (-W.b₂ / 12) * W.a₂ -
      (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 + -W.b₂ / 12 * (-W.a₁ / 2)) * W.a₁ +
      3 * (-W.b₂ / 12) ^ 2 - 2 * (-W.a₁ / 2) * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) = -W.c₄ / 48 := by
    simp only [c₄, b₂, b₄]; ring
  have e₆ : W.a₆ + -W.b₂ / 12 * W.a₄ + (-W.b₂ / 12) ^ 2 * W.a₂ + (-W.b₂ / 12) ^ 3 -
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 * W.a₃ - (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) ^ 2 -
      -W.b₂ / 12 * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) * W.a₁ = -W.c₆ / 864 := by
    simp only [c₆, b₂, b₄, b₆]; ring
  ext
  · simp only [variableChange_a₁, weierstrass_curve_from_int]; ring
  · simp only [variableChange_a₂, weierstrass_curve_from_int, b₂]; ring
  · simp only [variableChange_a₃, weierstrass_curve_from_int]; ring
  · simp only [variableChange_a₄, weierstrass_curve_from_int, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₄, hc₄]; field_simp; ring
  · simp only [variableChange_a₆, weierstrass_curve_from_int, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₆, c6_ne_zero]; field_simp; ring

private lemma exists_short_weierstrass_form (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0) :
    ∃ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 ∧ no_high_power_divisibility A B ∧
      ∃ C : VariableChange ℚ, C • W = weierstrass_curve_from_int A B := by
  set h_dvd_trans : ℕ := W.c₄.den
  set scaled_lambda_le : ℕ := W.c₆.den
  have hn : ((h_dvd_trans * scaled_lambda_le : ℕ) : ℚ) ≠ 0 := by positivity
  have e₄ : W.c₄ * (h_dvd_trans : ℚ) = W.c₄.num := Rat.mul_den_eq_num W.c₄
  have e₆ : W.c₆ * (scaled_lambda_le : ℚ) = W.c₆.num := Rat.mul_den_eq_num W.c₆
  set A₀ : ℤ := -27 * W.c₄.num * (h_dvd_trans : ℤ) ^ 3 * (scaled_lambda_le : ℤ) ^ 4
  set B₀ : ℤ := -54 * W.c₆.num * (h_dvd_trans : ℤ) ^ 6 * (scaled_lambda_le : ℤ) ^ 5
  have hA₀ : (A₀ : ℚ) = -27 * W.c₄ * ((h_dvd_trans * scaled_lambda_le : ℕ) : ℚ) ^ 4 := by
    simp only [A₀]; push_cast
    linear_combination (27 * (h_dvd_trans : ℚ) ^ 3 * (scaled_lambda_le : ℚ) ^ 4) * e₄
  have hB₀ : (B₀ : ℚ) = -54 * W.c₆ * ((h_dvd_trans * scaled_lambda_le : ℕ) : ℚ) ^ 6 := by
    simp only [B₀]; push_cast
    linear_combination (54 * (h_dvd_trans : ℚ) ^ 6 * (scaled_lambda_le : ℚ) ^ 5) * e₆
  have h_eventually_2 : (elliptic_curve_discriminant A₀ B₀ : ℚ) = -136048896 * ((h_dvd_trans * scaled_lambda_le : ℕ) : ℚ) ^ 12 * W.Δ := by
    simp only [elliptic_curve_discriminant]; push_cast
    rw [hA₀, hB₀]
    push_cast
    linear_combination 78732 * ((h_dvd_trans : ℚ) * scaled_lambda_le) ^ 12 * W.c_relation
  have h_common_denom : elliptic_curve_discriminant A₀ B₀ ≠ 0 := by
    intro h
    have : (elliptic_curve_discriminant A₀ B₀ : ℚ) = 0 := by exact_mod_cast h
    rw [h_eventually_2] at this
    exact hΔ ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  obtain ⟨A, B, v, boolean_component_weight, hR, hAv, h_special_eigvec⟩ := minimal_form_existence A₀ B₀ h_common_denom
  have hD : elliptic_curve_discriminant A B ≠ 0 := by
    intro h
    apply h_common_denom
    rw [hAv, h_special_eigvec]
    simp only [elliptic_curve_discriminant] at h ⊢
    linear_combination v ^ 12 * h
  refine ⟨A, B, hD, hR, variable_change_to_standard_form_valuation_height_bounds_5_3 W (u := (v : ℚ) / (h_dvd_trans * scaled_lambda_le : ℕ))
    (div_ne_zero (by exact_mod_cast boolean_component_weight) hn) ?_ ?_⟩
  · have a_zero_eq_v_pow : (A₀ : ℚ) = (v : ℚ) ^ 4 * A := by exact_mod_cast hAv
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hn)]
    linear_combination a_zero_eq_v_pow - hA₀
  · have eval_result_2 : (B₀ : ℚ) = (v : ℚ) ^ 6 * B := by exact_mod_cast h_special_eigvec
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 6 hn)]
    linear_combination eval_result_2 - hB₀

private lemma height_bounded_by_isomorphism {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := height_shift_bounded_main a b ha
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

private lemma height_limit_doubling (hL : canonical_height_convergence) {W : WeierstrassCurve ℚ}
    {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) (e : W.toAffine.Point ≃+ elliptic_curve_points_type A B) {a b : ℚ}
    (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (weierstrass_curve_from_int A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canonical_height_valuation_height_bounds_5_3 (e P))) := by
  obtain ⟨C, hC⟩ := height_bounded_by_isomorphism e ha he
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_geom_sum : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_geom_sum
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  simpa using (hL A B hD (e P)).sub hdiff

private lemma naive_height_unique_characterization {W : WeierstrassCurve ℚ} (h : W.toAffine.Point → ℝ) (h0 : h 0 = 0)
    (hs : ∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) :
    h = fun Q ↦ Q.naiveHeight := by
  funext Q
  match Q with
  | 0 =>
    rw [h0, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
    simp
  | .some x y hxy =>
    rw [hs, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs]

theorem conjecture_d_main_result : conjecture_d_valuation_height_bounds_5 := by
  intro hL c t hc h_intro_var_30 intro_hyp_2 W hΔ
  obtain ⟨A, B, hD, hR, C, hC⟩ := exists_short_weierstrass_form W hΔ
  obtain ⟨e, a, b, ha, he⟩ : ∃ e : W.toAffine.Point ≃+ elliptic_curve_points_type A B, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (weierstrass_curve_from_int A B).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h' := by
    have key : ∀ W₂ : WeierstrassCurve ℚ, C • W = W₂ →
        ∃ e : W.toAffine.Point ≃+ W₂.toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
          ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
            (h' : W₂.toAffine.Nonsingular (a * x + b) y'),
            e (.some x y h) = .some (a * x + b) y' h' := by
      rintro _ rfl
      exact variable_change_additive_map_valuation_height_bounds_5_2 W C
    exact key _ hC
  refine ⟨fun s hs ↦ ?_, fun h h0 hh P hP ↦ ?_⟩
  · have hcard := intro_hyp_2 A B hD (s.map e.toEquiv.toEmbedding) (by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hQ
      simpa using e.toAddMonoidHom.isOfFinAddOrder (hs P hP))
    simpa using hcard
  · obtain rfl := naive_height_unique_characterization h h0 hh
    rw [(height_limit_doubling hL hD e ha he P).limUnder_eq]
    have hnt : ¬ IsOfFinAddOrder (e P) := by
      intro h
      apply hP
      simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
    have ideal_restriction_norm_bound := h_intro_var_30 A B hD hR (e P) hnt
    have left_kernel_of_one_minus_eps : Real.log 2 ≤ log_height_bound_valuation_height_bounds_5_3 A B := Real.log_le_log (by norm_num) (le_max_right _ _)
    have hJ' : (1 / 2 : ℝ) ≤ log_height_bound_valuation_height_bounds_5_3 A B := by linarith [Real.log_two_gt_d9]
    nlinarith

end valuation_height_bounds_4
