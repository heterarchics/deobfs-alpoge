module
public import Proofs.singular_weierstrass_reduction

public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve PadicInt

variable {p : ℕ} [Fact p.Prime]

private def weierstrass_discriminant_weierstrass_curve_modular_arithmetic {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

private lemma toZMod_eq_zero_iff_dvd {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma toZMod_p_eq_zero : toZMod (p : ℤ_[p]) = 0 := toZMod_eq_zero_iff_dvd.2 dvd_rfl

private lemma p_pow_mul_eq_implies_dvd {u v : ℤ_[p]} (k : ℕ)
    (h : (p : ℤ_[p]) ^ k * u = (p : ℤ_[p]) ^ (k + 1) * v) : (p : ℤ_[p]) ∣ u := by
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero k ?_) (by rw [h]; ring)⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma discriminant_congruent_mod_p {a b c a' b' c' : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - a')
    (hb : (p : ℤ_[p]) ∣ b - b') (hc : (p : ℤ_[p]) ∣ c - c') :
    (p : ℤ_[p]) ∣ weierstrass_discriminant_weierstrass_curve_modular_arithmetic a b c - weierstrass_discriminant_weierstrass_curve_modular_arithmetic a' b' c' := by
  rw [← toZMod_eq_zero_iff_dvd, map_sub] at ha hb hc ⊢
  rw [sub_eq_zero] at ha hb hc ⊢
  simp only [weierstrass_discriminant_weierstrass_curve_modular_arithmetic, map_sub, map_add, map_mul, map_pow, map_ofNat, ha, hb, hc]

private lemma variable_change_coefficients (W : WeierstrassCurve ℤ_[p]) (r s t : ℤ_[p]) :
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₁ = W.a₁ + 2 * s ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₃ = W.a₃ + r * W.a₁ + 2 * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₄ =
      W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₆ =
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, and_self]

private lemma variable_change_preserving_reductions_divisibility {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : divisibility_conditions W 1 1 2 2 3)
    (hW' : divisibility_conditions ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := variable_change_coefficients W r s t
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, dense_in⟩, ⟨A₄, h_kahler_diff⟩, ⟨wronskian_set, h_val_four_w⟩⟩ := hW
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, h_b3_exists⟩, ⟨B₄, h_b4_exists⟩, ⟨upper_set_2, h_last_6⟩⟩ := hW'
  rw [h₁, hA₁] at hB₁
  rw [h₂, hA₁, hA₂] at hB₂
  rw [h₃, hA₁, dense_in] at h_b3_exists
  rw [h₄, hA₁, hA₂, dense_in, h_kahler_diff] at h_b4_exists
  rw [h₆, hA₁, hA₂, dense_in, h_kahler_diff, h_val_four_w] at h_last_6
  have e₁ := congrArg toZMod hB₁
  have e₃ := congrArg toZMod h_b3_exists
  have e₄ := congrArg toZMod h_b4_exists
  have e₆ := congrArg toZMod h_last_6
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_p_eq_zero] at e₁ e₃ e₄ e₆
  have hr : (p : ℤ_[p]) ∣ r := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 4) (by norm_num)]
    linear_combination (3 * toZMod r ^ 2 + 2 * toZMod s * toZMod t) * e₄ +
      2 * toZMod s * toZMod t ^ 2 * e₁ - 8 * toZMod r * e₆ - 4 * toZMod r * toZMod t * e₃
  obtain ⟨x, rfl⟩ := hr
  have e₂ := congrArg toZMod hB₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_p_eq_zero] at e₂ e₆
  have hs : (p : ℤ_[p]) ∣ s := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₂
  have ht : (p : ℤ_[p]) ∣ t := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₆
  obtain ⟨z, rfl⟩ := ht
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := p_pow_mul_eq_implies_dvd 2
    (v := wronskian_set + x * A₄ + x ^ 2 * A₂ + x ^ 3 - z * A₃ - x * z * A₁ - upper_set_2) (by linear_combination -h_last_6)
  rw [← toZMod_eq_zero_iff_dvd, map_pow, pow_eq_zero_iff two_ne_zero,
    toZMod_eq_zero_iff_dvd] at hz
  exact ⟨dvd_mul_right _ _, hs, by rw [pow_two]; exact mul_dvd_mul_left _ hz⟩

private lemma discriminant_div_7_invariance {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : divisibility_conditions W 1 1 2 2 3)
    (hW' : divisibility_conditions ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3)
    (h : (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W) :
    (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := variable_change_preserving_reductions_divisibility hW hW'
  obtain ⟨_, h₂, _, h₄, h₆⟩ := variable_change_coefficients W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, dense_in⟩, ⟨A₄, h_kahler_diff⟩, ⟨wronskian_set, h_val_four_w⟩⟩ := hW
  set π : ℤ_[p] := (p : ℤ_[p])
  have hD : weierstrass_discriminant_expr W = π ^ 6 * weierstrass_discriminant_weierstrass_curve_modular_arithmetic A₂ A₄ wronskian_set := by
    rw [weierstrass_discriminant_expr, weierstrass_discriminant_weierstrass_curve_modular_arithmetic, hA₂, h_kahler_diff, h_val_four_w]
    ring
  have hD' : weierstrass_discriminant_expr ((⟨1, π * x, π * y, π ^ 2 * z⟩ : VariableChange ℤ_[p]) • W) =
      π ^ 6 * weierstrass_discriminant_weierstrass_curve_modular_arithmetic (A₂ + 3 * x + π * (-(y * A₁) - y ^ 2))
        (A₄ + 2 * x * A₂ + 3 * x ^ 2 + π * (-(y * A₃) - (z + x * y) * A₁ - 2 * y * z))
        (wronskian_set + x * A₄ + x ^ 2 * A₂ + x ^ 3 + π * (-(z * A₃) - z ^ 2 - x * z * A₁)) := by
    rw [weierstrass_discriminant_expr, weierstrass_discriminant_weierstrass_curve_modular_arithmetic, h₂, h₄, h₆, hA₁, hA₂, dense_in, h_kahler_diff, h_val_four_w]
    ring
  have hT : weierstrass_discriminant_weierstrass_curve_modular_arithmetic (A₂ + 3 * x) (A₄ + 2 * x * A₂ + 3 * x ^ 2)
      (wronskian_set + x * A₄ + x ^ 2 * A₂ + x ^ 3) = weierstrass_discriminant_weierstrass_curve_modular_arithmetic A₂ A₄ wronskian_set := by
    simp only [weierstrass_discriminant_weierstrass_curve_modular_arithmetic]
    ring
  have hp : (p : ℤ_[p]) ^ 6 ≠ 0 := pow_ne_zero 6 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hD, pow_succ, mul_dvd_mul_iff_left hp] at h
  rw [hD', pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← hT] at h
  refine (dvd_sub_left h).1 (discriminant_congruent_mod_p ?_ ?_ ?_) <;>
    exact ⟨_, add_sub_cancel_left _ _⟩

private lemma a2_div_2_invariance {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : divisibility_conditions W 1 1 2 3 4)
    (hW' : divisibility_conditions ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 3 4)
    (h : (p : ℤ_[p]) ^ 2 ∣ W.a₂) :
    (p : ℤ_[p]) ^ 2 ∣ ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ := by
  have weaken {V : WeierstrassCurve ℤ_[p]} (hV : divisibility_conditions V 1 1 2 3 4) :
      divisibility_conditions V 1 1 2 2 3 :=
    ⟨hV.1, hV.2.1, hV.2.2.1, (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.1,
      (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.2⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := variable_change_preserving_reductions_divisibility (weaken hW) (weaken hW')
  obtain ⟨_, h₂, _, h₄, h₆⟩ := variable_change_coefficients W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, dense_in⟩, ⟨A₄, h_kahler_diff⟩, ⟨wronskian_set, h_val_four_w⟩⟩ := hW
  obtain ⟨-, -, -, ⟨B₄, h_b4_exists⟩, ⟨upper_set_2, h_last_6⟩⟩ := hW'
  rw [h₄, hA₁, hA₂, dense_in, h_kahler_diff] at h_b4_exists
  rw [h₆, hA₁, hA₂, dense_in, h_kahler_diff, h_val_four_w] at h_last_6
  have e₄ := p_pow_mul_eq_implies_dvd 2 (u := 2 * x * A₂ + 3 * x ^ 2)
    (v := B₄ - A₄ + y * A₃ + (z + x * y) * A₁ + 2 * y * z) (by linear_combination h_b4_exists)
  have e₆ := p_pow_mul_eq_implies_dvd 3 (u := x ^ 2 * A₂ + x ^ 3)
    (v := upper_set_2 - wronskian_set - x * A₄ + z * A₃ + z ^ 2 + x * z * A₁) (by linear_combination h_last_6)
  rw [← toZMod_eq_zero_iff_dvd] at e₄ e₆
  simp only [map_add, map_mul, map_pow, map_ofNat] at e₄ e₆
  have hx : (p : ℤ_[p]) ∣ x := by
    rw [← toZMod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 3) (by norm_num)]
    linear_combination toZMod x * e₄ - 2 * e₆
  obtain ⟨w, rfl⟩ := hx
  rw [h₂, hA₁, show ∀ a : ℤ_[p], a - p * y * (p ^ 1 * A₁) + 3 * (p * (p * w)) - (p * y) ^ 2 =
    a + p ^ 2 * (3 * w - y * A₁ - y ^ 2) from fun _ => by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem divisibility_transfer_type_II_weierstrass_curve_modular_arithmetic_2 : divisibility_transfer_type_II_weierstrass_curve_modular_arithmetic_3 := by
  intro p _ W W' ⟨r, s, t, hW'⟩
  subst hW'
  exact ⟨discriminant_div_7_invariance, a2_div_2_invariance⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
