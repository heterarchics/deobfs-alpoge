module
public import Proofs.lseries_height_regulator

namespace valuation_height_bounds_4

open WeierstrassCurve Filter Topology Real

section Substitution

variable (W : WeierstrassCurve ℚ) (v : ℚ)

private def transformed_weierstrass_curve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -27 * W.c₄ / v ^ 4, -54 * W.c₆ / v ^ 6⟩

private def transformed_x_coordinate (x : ℚ) : ℚ := (36 * x + 3 * W.b₂) / v ^ 2

private def transformed_y_coordinate (x y : ℚ) : ℚ := 108 * (2 * y + W.a₁ * x + W.a₃) / v ^ 3

variable {W v}

private lemma mul_eq_zero_iff_of_ne_zero {c a b : ℚ} (hc : c ≠ 0) (h : a = c * b) : a = 0 ↔ b = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

private lemma affine_equation_invariance (boolean_component_weight : v ≠ 0) (x y : ℚ) :
    (transformed_weierstrass_curve W v).toAffine.Equation (transformed_x_coordinate W v x) (transformed_y_coordinate W v x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  refine mul_eq_zero_iff_of_ne_zero (c := 46656 / v ^ 6) (by positivity) ?_
  simp only [transformed_weierstrass_curve, transformed_x_coordinate, transformed_y_coordinate, c₄, c₆, b₂, b₄, b₆]
  field_simp
  ring

private lemma nonsingular_iff_under_map (boolean_component_weight : v ≠ 0) (x y : ℚ) :
    (transformed_weierstrass_curve W v).toAffine.Nonsingular (transformed_x_coordinate W v x) (transformed_y_coordinate W v x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', affine_equation_invariance boolean_component_weight]
  refine and_congr_right fun _ => ?_
  have hX : (transformed_weierstrass_curve W v).a₁ * transformed_y_coordinate W v x y -
      (3 * transformed_x_coordinate W v x ^ 2 + 2 * (transformed_weierstrass_curve W v).a₂ * transformed_x_coordinate W v x +
        (transformed_weierstrass_curve W v).a₄) =
      648 / v ^ 4 * (2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) -
        W.a₁ * (2 * y + W.a₁ * x + W.a₃)) := by
    simp only [transformed_weierstrass_curve, transformed_x_coordinate, transformed_y_coordinate, c₄, b₂, b₄]
    field_simp
    ring
  have hY : 2 * transformed_y_coordinate W v x y + (transformed_weierstrass_curve W v).a₁ * transformed_x_coordinate W v x +
      (transformed_weierstrass_curve W v).a₃ = 216 / v ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by
    simp only [transformed_weierstrass_curve, transformed_y_coordinate]
    field_simp
    ring
  have h4 : (648 : ℚ) / v ^ 4 ≠ 0 := by positivity
  have h3 : (216 : ℚ) / v ^ 3 ≠ 0 := by positivity
  rw [hX, hY, ← not_iff_not, not_or, not_or, not_not, not_not, not_not, not_not,
    mul_eq_zero, mul_eq_zero, or_iff_right h4, or_iff_right h3]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 / 2 + W.a₁ * h2 / 2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1 - W.a₁ * h2, h2⟩

private lemma x_coordinate_scaling (boolean_component_weight : v ≠ 0) (x₁ x₂ : ℚ) :
    transformed_x_coordinate W v x₁ - transformed_x_coordinate W v x₂ = 36 / v ^ 2 * (x₁ - x₂) := by
  simp only [transformed_x_coordinate]
  field_simp
  ring

private lemma x_coordinate_injective (boolean_component_weight : v ≠ 0) {x₁ x₂ : ℚ} :
    transformed_x_coordinate W v x₁ = transformed_x_coordinate W v x₂ ↔ x₁ = x₂ := by
  rw [← sub_eq_zero, x_coordinate_scaling boolean_component_weight, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

private lemma y_coordinate_difference_formula (boolean_component_weight : v ≠ 0) (x y₁ y₂ : ℚ) :
    transformed_y_coordinate W v x y₁ -
        (transformed_weierstrass_curve W v).toAffine.negY (transformed_x_coordinate W v x) (transformed_y_coordinate W v x y₂) =
      216 / v ^ 3 * (y₁ - W.toAffine.negY x y₂) := by
  simp only [Affine.negY, transformed_weierstrass_curve, transformed_y_coordinate]
  field_simp
  ring

private lemma point_equality_iff (boolean_component_weight : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} :
    (transformed_x_coordinate W v x₁ = transformed_x_coordinate W v x₂ ∧ transformed_y_coordinate W v x₁ y₁ =
        (transformed_weierstrass_curve W v).toAffine.negY (transformed_x_coordinate W v x₂) (transformed_y_coordinate W v x₂ y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
  rw [x_coordinate_injective boolean_component_weight]
  refine ⟨fun ⟨hx, hy⟩ => ⟨hx, ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩ <;> subst hx
  · rwa [← sub_eq_zero, y_coordinate_difference_formula boolean_component_weight, mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero] at hy
  · rw [← sub_eq_zero, y_coordinate_difference_formula boolean_component_weight, hy, sub_self, mul_zero]

private lemma slope_under_variable_change (boolean_component_weight : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (transformed_weierstrass_curve W v).toAffine.slope (transformed_x_coordinate W v x₁) (transformed_x_coordinate W v x₂)
        (transformed_y_coordinate W v x₁ y₁) (transformed_y_coordinate W v x₂ y₂) =
      3 * (2 * W.toAffine.slope x₁ x₂ y₁ y₂ + W.a₁) / v := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : transformed_y_coordinate W v x₁ y₁ ≠
        (transformed_weierstrass_curve W v).toAffine.negY (transformed_x_coordinate W v x₂) (transformed_y_coordinate W v x₂ y₂) :=
      fun h => hxy ((point_equality_iff boolean_component_weight).1 ⟨(x_coordinate_injective boolean_component_weight).2 hx, h⟩)
    have h_eval_pair : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx h_eval_pair
    have hD : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have e1 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      simp only [Affine.negY]
      ring
    have e2 : transformed_y_coordinate W v x₁ y₁ -
        (transformed_weierstrass_curve W v).toAffine.negY (transformed_x_coordinate W v x₁) (transformed_y_coordinate W v x₁ y₁) =
        216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      rw [y_coordinate_difference_formula boolean_component_weight, e1]
    rw [e1, e2]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
        (2 * y₁ + W.a₁ * x₁ + W.a₃) = ℓ := ⟨_, rfl⟩
    have h_mem_prime_factors := (div_eq_iff hD).1 hℓ
    have hden : 216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ≠ 0 := mul_ne_zero (by positivity) hD
    rw [hℓ, div_eq_iff hden]
    simp only [transformed_weierstrass_curve, transformed_x_coordinate, c₄, b₂, b₄]
    linear_combination (1296 / v ^ 4) * h_mem_prime_factors
  · have hx' : transformed_x_coordinate W v x₁ ≠ transformed_x_coordinate W v x₂ :=
      fun h => hx ((x_coordinate_injective boolean_component_weight).1 h)
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [x_coordinate_scaling boolean_component_weight]
    simp only [transformed_y_coordinate]
    field_simp
    ring

private lemma addX_compatibility (boolean_component_weight : v ≠ 0) (x₁ x₂ ℓ : ℚ) :
    (transformed_weierstrass_curve W v).toAffine.addX (transformed_x_coordinate W v x₁) (transformed_x_coordinate W v x₂)
        (3 * (2 * ℓ + W.a₁) / v) = transformed_x_coordinate W v (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, transformed_weierstrass_curve, transformed_x_coordinate, b₂]
  field_simp
  ring

private lemma addY_compatibility (boolean_component_weight : v ≠ 0) (x₁ x₂ y₁ ℓ : ℚ) :
    (transformed_weierstrass_curve W v).toAffine.addY (transformed_x_coordinate W v x₁) (transformed_x_coordinate W v x₂)
        (transformed_y_coordinate W v x₁ y₁) (3 * (2 * ℓ + W.a₁) / v) =
      transformed_y_coordinate W v (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, transformed_weierstrass_curve,
    transformed_x_coordinate, transformed_y_coordinate, b₂]
  field_simp
  ring

private noncomputable def point_map_x (boolean_component_weight : v ≠ 0) :
    W.toAffine.Point → (transformed_weierstrass_curve W v).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    .some (transformed_x_coordinate W v x) (transformed_y_coordinate W v x y) ((nonsingular_iff_under_map boolean_component_weight x y).2 h)

private noncomputable def point_group_hom (boolean_component_weight : v ≠ 0) :
    W.toAffine.Point →+ (transformed_weierstrass_curve W v).toAffine.Point where
  toFun := point_map_x boolean_component_weight
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have h' := (point_equality_iff boolean_component_weight).2 hxy
      rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      exact (Affine.Point.add_of_Y_eq h'.1 h'.2).symm
    · have h' := fun h => hxy ((point_equality_iff (v := v) boolean_component_weight).1 h)
      rw [Affine.Point.add_some hxy]
      simp only [point_map_x]
      rw [Affine.Point.add_some h', Affine.Point.some.injEq, slope_under_variable_change boolean_component_weight h₁.1 h₂.1 hxy,
        addX_compatibility boolean_component_weight, addY_compatibility boolean_component_weight]
      exact ⟨rfl, rfl⟩

private lemma point_group_hom_some (boolean_component_weight : v ≠ 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    point_group_hom boolean_component_weight (.some x y h) =
      .some (transformed_x_coordinate W v x) (transformed_y_coordinate W v x y) ((nonsingular_iff_under_map boolean_component_weight x y).2 h) :=
  rfl

private lemma point_group_hom_bijective (boolean_component_weight : v ≠ 0) : Function.Bijective (point_group_hom (W := W) boolean_component_weight) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · exact absurd h (by rw [point_group_hom_some]; exact fun h => nomatch h)
    · exact absurd h (by rw [point_group_hom_some]; exact fun h => nomatch h)
    · rw [point_group_hom_some, point_group_hom_some, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain rfl := (x_coordinate_injective boolean_component_weight).1 hx
      have hy' : y₁ = y₂ := by
        simp only [transformed_y_coordinate] at hy
        field_simp at hy
        linarith
      subst hy'
      rfl
  · rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨.zero, rfl⟩
    · obtain ⟨x, rfl⟩ : ∃ x, transformed_x_coordinate W v x = x' :=
        ⟨(v ^ 2 * x' - 3 * W.b₂) / 36, by simp only [transformed_x_coordinate]; field_simp; ring⟩
      obtain ⟨y, rfl⟩ : ∃ y, transformed_y_coordinate W v x y = y' :=
        ⟨(v ^ 3 * y' / 108 - W.a₁ * x - W.a₃) / 2, by simp only [transformed_y_coordinate]; field_simp; ring⟩
      exact ⟨.some x y ((nonsingular_iff_under_map boolean_component_weight x y).1 h'), rfl⟩

end Substitution

section measure_minkowski_constructions

open Height

private lemma log_height_linear_bound_valuation_height_bounds_5 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * Real.log 2 + logHeight₁ a + logHeight₁ b) := by
  have h1 := logHeight₁_add_le (a * x) b
  have h2 := logHeight₁_mul_le a x
  linarith

variable {W : WeierstrassCurve ℚ} {v : ℚ}

private lemma naive_height_bounded_difference (boolean_component_weight : v ≠ 0) :
    ∃ K : ℝ, ∀ P : W.toAffine.Point, |(point_group_hom boolean_component_weight P).naiveHeight - P.naiveHeight| ≤ K := by
  set K₁ := totalWeight ℚ * Real.log 2 + logHeight₁ (36 / v ^ 2) + logHeight₁ (3 * W.b₂ / v ^ 2)
  set K₂ := totalWeight ℚ * Real.log 2 + logHeight₁ (v ^ 2 / 36) + logHeight₁ (-W.b₂ / 12)
  have hK₂ : 0 ≤ K₂ := by
    have := zero_le_logHeight₁ (v ^ 2 / 36)
    have := zero_le_logHeight₁ (-W.b₂ / 12)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (totalWeight ℚ)) (Real.log_pos
      (by norm_num : (1 : ℝ) < 2)).le
    linarith
  refine ⟨max K₁ K₂, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · change |(0 : (transformed_weierstrass_curve W v).toAffine.Point).naiveHeight -
      (0 : W.toAffine.Point).naiveHeight| ≤ _
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    simpa using le_max_of_le_right hK₂
  · rw [point_group_hom_some, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    have e1 : transformed_x_coordinate W v x = 36 / v ^ 2 * x + 3 * W.b₂ / v ^ 2 := by
      simp only [transformed_x_coordinate]
      ring
    have e2 : x = v ^ 2 / 36 * transformed_x_coordinate W v x + -W.b₂ / 12 := by
      simp only [transformed_x_coordinate]
      field_simp
      ring
    have h1 := log_height_linear_bound_valuation_height_bounds_5 (36 / v ^ 2) (3 * W.b₂ / v ^ 2) x
    have h2 := log_height_linear_bound_valuation_height_bounds_5 (v ^ 2 / 36) (-W.b₂ / 12) (transformed_x_coordinate W v x)
    rw [← e1] at h1
    rw [← e2] at h2
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_left K₁ K₂]
    · linarith [le_max_right K₁ K₂]

private lemma height_bounded_isomorphism_exists (boolean_component_weight : v ≠ 0) (W' : WeierstrassCurve ℚ)
    (hW' : W' = transformed_weierstrass_curve W v) :
    ∃ (e : W.toAffine.Point ≃+ W'.toAffine.Point) (K : ℝ),
      ∀ P, |(e P).naiveHeight - P.naiveHeight| ≤ K := by
  subst hW'
  obtain ⟨K, hK⟩ := naive_height_bounded_difference (W := W) boolean_component_weight
  exact ⟨AddEquiv.ofBijective (point_group_hom boolean_component_weight) (point_group_hom_bijective boolean_component_weight), K, hK⟩

end measure_minkowski_constructions

private lemma tendsto_preserved_under_bounded_perturbation {f g : ℕ → ℝ} {K L : ℝ} (hK : ∀ m, |g m - f m| ≤ K)
    (hg : Tendsto (fun m => g m / 4 ^ m) atTop (𝓝 L)) :
    Tendsto (fun m => f m / 4 ^ m) atTop (𝓝 L) := by
  have h0 : Tendsto (fun m : ℕ => K / (4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd : Tendsto (fun m => (g m - f m) / 4 ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h0
    have h4_neg_u : (0 : ℝ) < 4 ^ m := pow_pos (by norm_num) m
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h4_neg_u]
    exact div_le_div_of_nonneg_right (hK m) h4_neg_u.le
  have := hg.sub hd
  simp only [sub_zero] at this
  refine this.congr fun m => ?_
  ring

private lemma weierstrass_c4_c6_divisibility_bound (exists_orthogonal_nilpotent_element : bounded_sixth_power_divisor) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : minimal_discriminant W) (w : ℕ) (hw : 0 < w) (h4 : (w : ℤ) ^ 4 ∣ 27 * W.c₄)
    (reduction_coordinate_height_dichotomy : (w : ℤ) ^ 6 ∣ 54 * W.c₆) : w ≤ 36 := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_left w 6
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right w 6
  have hg : 0 < Nat.gcd w 6 := Nat.gcd_pos_of_pos_right w (by norm_num : 0 < 6)
  have hcop : Nat.Coprime d k := by
    have := Nat.coprime_div_gcd_div_gcd (m := w) (n := 6) hg
    have e1 : w / Nat.gcd w 6 = d :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hd)
    have e2 : 6 / Nat.gcd w 6 = k :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hk)
    rwa [e1, e2] at this
  have moller_character_formula : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      omega
    · exact h
  have h_cond : ((Nat.gcd w 6 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hwz : (w : ℤ) = (Nat.gcd w 6 : ℤ) * d := by exact_mod_cast hd
  have h_gcd_eq_six : (6 : ℤ) = (Nat.gcd w 6 : ℤ) * k := by exact_mod_cast hk
  have hcz : IsCoprime (d : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have term_pdqzkf : (d : ℤ) ^ 4 ∣ W.c₄ := by
    have : (w : ℤ) ^ 4 ∣ 6 ^ 4 * W.c₄ := h4.trans ⟨48, by ring⟩
    rw [hwz, h_gcd_eq_six, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 4 h_cond)).1 this)
  have h_derivation_apply : (d : ℤ) ^ 6 ∣ W.c₆ := by
    have : (w : ℤ) ^ 6 ∣ 6 ^ 6 * W.c₆ := reduction_coordinate_height_dichotomy.trans ⟨864, by ring⟩
    rw [hwz, h_gcd_eq_six, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 6 h_cond)).1 this)
  have h_degree_bound_19 : d ≤ 6 := exists_orthogonal_nilpotent_element W hΔ hW d moller_character_formula term_pdqzkf h_derivation_apply
  have h_exponent_ge_six : Nat.gcd w 6 ≤ 6 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right w 6)
  rw [hd]
  calc Nat.gcd w 6 * d ≤ 6 * 6 := Nat.mul_le_mul h_exponent_ge_six h_degree_bound_19
    _ = 36 := by norm_num

private lemma log_bound_by_max : ∃ c : ℝ, 0 < c ∧ ∀ X M : ℝ, 1 ≤ X → X ≤ 36 ^ 12 * M →
    c * Real.log X ≤ Real.log (max M 2) := by
  obtain ⟨N, card_def_x⟩ : ∃ N : ℝ, N = 36 ^ 12 := ⟨_, rfl⟩
  have hN : 2 ≤ N := by rw [card_def_x]; norm_num
  have log_bound_2 : 0 < Real.log N := Real.log_pos (by linarith)
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_divisibility_2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  refine ⟨Real.log 2 / (2 * Real.log N), by positivity, fun X M hX block_action_eq => ?_⟩
  rw [← card_def_x] at block_action_eq
  have hc : Real.log 2 / (2 * Real.log N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 * (2 * Real.log N) = Real.log N := by ring
    linarith
  have h_log_x_ge_one : 0 ≤ Real.log X := Real.log_nonneg hX
  have h_le_max_right : Real.log 2 ≤ Real.log (max M 2) := Real.log_le_log (by norm_num) (le_max_right _ _)
  rcases le_or_gt X (N ^ 2) with h_j_bound_2 | h_vanishing_graded
  · have : Real.log X ≤ 2 * Real.log N := by
      calc Real.log X ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) h_j_bound_2
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    calc Real.log 2 / (2 * Real.log N) * Real.log X
        ≤ Real.log 2 / (2 * Real.log N) * (2 * Real.log N) := by gcongr
      _ = Real.log 2 := by field_simp
      _ ≤ _ := h_le_max_right
  · have h_pos_n : 0 < N := by linarith
    have hM : X / N ≤ M := by   rw [div_le_iff₀ h_pos_n]; linarith
    have h_exp_decay_bound : 0 < X / N := by positivity
    have h1 : Real.log X - Real.log N ≤ Real.log (max M 2) := by
      rw [← Real.log_div (by linarith) h_pos_n.ne']
      exact Real.log_le_log h_exp_decay_bound (hM.trans (le_max_left _ _))
    have h2 : 2 * Real.log N <  Real.log X := by
      calc 2 * Real.log N = Real.log (N ^ 2) := by rw [Real.log_pow]; push_cast; ring
        _ < Real.log X := Real.log_lt_log (by positivity) h_vanishing_graded
    calc Real.log 2 / (2 * Real.log N) * Real.log X ≤ 1 / 2 * Real.log X := by gcongr
      _ ≤ _ := by linarith

public theorem rational_point_implication_main : rational_point_implication := by
  intro exists_orthogonal_nilpotent_element h_implies_valuation
  obtain ⟨c, hc, hsize⟩ := log_bound_by_max
  refine ⟨c, hc, fun W hΔ hW => ?_⟩
  have hbound := weierstrass_c4_c6_divisibility_bound exists_orthogonal_nilpotent_element W hΔ hW
  have hP1 : ((1 : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ ((1 : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by simp
  obtain ⟨eta_in_interval, find_greatest_le_six⟩ := Nat.findGreatest_spec
    (P := fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) (m := 1) (n := 36)
    (by norm_num) hP1
  set u := Nat.findGreatest
    (fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) 36 with h_u_exists_2
  have hu1 : 1 ≤ u := Nat.le_findGreatest (by norm_num) hP1
  have is_unit_36 : u ≤ 36 := Nat.findGreatest_le 36
  obtain ⟨a, ha⟩ := eta_in_interval
  obtain ⟨b, hb⟩ := find_greatest_le_six
  have boolean_component_weight : (u : ℚ) ≠ 0 := by
    have : (0 : ℚ) < u := by exact_mod_cast hu1
    exact this.ne'
  have haq : (27 : ℚ) * W.c₄ = (u : ℚ) ^ 4 * a := by exact_mod_cast ha
  have hbq : (54 : ℚ) * W.c₆ = (u : ℚ) ^ 6 * b := by exact_mod_cast hb
  have h_separation_2 : weierstrass_curve_from_int (-a) (-b) = transformed_weierstrass_curve (W.baseChange ℚ) u := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [weierstrass_curve_from_int, transformed_weierstrass_curve, WeierstrassCurve.baseChange, map_c₄,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination haq
    · simp only [weierstrass_curve_from_int, transformed_weierstrass_curve, WeierstrassCurve.baseChange, map_c₆,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination hbq
  have hdisc : elliptic_curve_discriminant (-a) (-b) ≠ 0 := by
    intro h
    apply hΔ
    have hrel := W.c_relation
    have e1 : ((u : ℤ) ^ 4 * a) ^ 3 = (27 * W.c₄) ^ 3 := by rw [ha]
    have e2 : ((u : ℤ) ^ 6 * b) ^ 2 = (54 * W.c₆) ^ 2 := by rw [hb]
    have key : elliptic_curve_discriminant (-a) (-b) * (u : ℤ) ^ 12 = -78732 * (1728 * W.Δ) := by
      simp only [elliptic_curve_discriminant]
      linear_combination -4 * e1 + 27 * e2 + 78732 * hrel
    rw [h, zero_mul] at key
    linarith
  have h_main_bound_2 : no_high_power_divisibility (-a) (-b) := by
    intro p hp ⟨nonneg_eight_m0, w_nonneg_product⟩
    have u_pow_div : ((u * p : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ := by
      rw [ha]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 nonneg_eight_m0)
    have divisibility_contradiction : ((u * p : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by
      rw [hb]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 w_nonneg_product)
    have bound_monotone_exponent : u * p ≤ u :=
      Nat.le_findGreatest (hbound _ (Nat.mul_pos hu1 hp.pos) u_pow_div divisibility_contradiction) ⟨u_pow_div, divisibility_contradiction⟩
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using bound_monotone_exponent) hu1
    have := hp.two_le
    omega
  have log_height_upper_bound_height_bounds_and_monotonicity : c * log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ≤ log_height_bound_valuation_height_bounds_5_3 (-a) (-b) := by
    have hX : curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) =
        max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
      simp only [curve_invariant_max_norm, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
    rw [hX, log_height_bound_valuation_height_bounds_5_3]
    apply hsize
    · by_cases h4 : W.c₄ = 0
      · have reduction_coordinate_height_dichotomy : W.c₆ ≠ 0 := by
          intro reduction_coordinate_height_dichotomy
          apply hΔ
          have := W.c_relation
          rw [h4, reduction_coordinate_height_dichotomy] at this
          linarith
        have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs reduction_coordinate_height_dichotomy
        exact le_max_of_le_right (one_le_pow₀ this)
      · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
        exact le_max_of_le_left (one_le_pow₀ this)
    · have hu' : (u : ℝ) ≤ 36 := by exact_mod_cast is_unit_36
      have h_eval_ne_zero_5 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have ball_image_subset : (27 : ℝ) * W.c₄ = (u : ℝ) ^ 4 * a := by exact_mod_cast ha
      have commutator_in_r : (54 : ℝ) * W.c₆ = (u : ℝ) ^ 6 * b := by exact_mod_cast hb
      have idempotent_commutes_with_a := congrArg abs ball_image_subset
      have matrix_dim := congrArg abs commutator_in_r
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)] at idempotent_commutes_with_a
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 54),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)] at matrix_dim
      have choice_K_times_bound_choice_cardinality_bounds_2 : |(W.c₄ : ℝ)| ≤ 36 ^ 4 * |(a : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_eval_ne_zero_5 hu' 4) (abs_nonneg (a : ℝ))
        linarith [abs_nonneg (W.c₄ : ℝ)]
      have choice_divides_power_of_two : |(W.c₆ : ℝ)| ≤ 36 ^ 6 * |(b : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_eval_ne_zero_5 hu' 6) (abs_nonneg (b : ℝ))
        linarith [abs_nonneg (W.c₆ : ℝ)]
      have commutator_prop_imp : |(W.c₄ : ℝ)| ^ 3 ≤ 36 ^ 12 * |(a : ℝ)| ^ 3 := by
        calc |(W.c₄ : ℝ)| ^ 3 ≤ (36 ^ 4 * |(a : ℝ)|) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) choice_K_times_bound_choice_cardinality_bounds_2 3
          _ = 36 ^ 12 * |(a : ℝ)| ^ 3 := by ring
      have h_mul_le_11 : |(W.c₆ : ℝ)| ^ 2 ≤ 36 ^ 12 * (b : ℝ) ^ 2 := by
        calc |(W.c₆ : ℝ)| ^ 2 ≤ (36 ^ 6 * |(b : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) choice_divides_power_of_two 2
          _ = 36 ^ 12 * (b : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      push_cast
      rw [abs_neg, neg_sq]
      refine max_le (commutator_prop_imp.trans ?_) (h_mul_le_11.trans ?_)
      · gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _
  obtain ⟨e, K, hK⟩ := height_bounded_isomorphism_exists (W := W.baseChange ℚ) boolean_component_weight (weierstrass_curve_from_int (-a) (-b)) h_separation_2
  refine ⟨-a, -b, e, hdisc, h_main_bound_2, log_height_upper_bound_height_bounds_and_monotonicity, fun P => ?_⟩
  unfold naive_height_limit
  refine Tendsto.limUnder_eq (tendsto_preserved_under_bounded_perturbation (f := fun m => ((2 ^ m) • P).naiveHeight)
    (g := fun m => ((2 ^ m) • e P).naiveHeight) (K := K) (fun m => ?_)
    (h_implies_valuation (-a) (-b) hdisc (e P)))
  rw [← map_nsmul]
  exact hK _

end valuation_height_bounds_4
