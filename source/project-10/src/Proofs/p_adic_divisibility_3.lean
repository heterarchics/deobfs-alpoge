module
public import Proofs.singular_weierstrass_reduction

public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma p_pow_dvd_iff_valuation_ge {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma valuation_exact_power {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x)
    (h' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) : x.valuation = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h' (dvd_zero _)
  rw [p_pow_dvd_iff_valuation_ge hx] at h h'
  omega

private lemma not_dvd_p_is_unit {c : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ c) : IsUnit c := by
  by_contra hc
  exact h ((PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.not_isUnit_iff.mp hc))

private lemma two_pow_three_pow_is_unit_p_adic (hp : 5 ≤ p) (a b : ℕ) :
    IsUnit ((2 : ℤ_[p]) ^ a * 3 ^ b) := by
  refine not_dvd_p_is_unit fun h => ?_
  have h' : (p : ℤ_[p]) ^ 1 ∣ ((2 ^ a * 3 ^ b : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h'
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h'
  rcases hpr.dvd_mul.mp hdvd with h₂ | h₃
  · have := Nat.le_of_dvd two_pos (hpr.dvd_of_dvd_pow h₂)
    omega
  · have := Nat.le_of_dvd three_pos (hpr.dvd_of_dvd_pow h₃)
    omega

private lemma c_two_pow_three_pow_is_unit (hp : 5 ≤ p) {c : ℤ_[p]} (a b : ℕ) (h : c = 2 ^ a * 3 ^ b) :
    IsUnit c :=
  h ▸ two_pow_three_pow_is_unit_p_adic hp a b

private lemma pow_dvd_mul_pow_dvd {x y : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) : (p : ℤ_[p]) ^ (a + b) ∣ x * y :=
  pow_add (p : ℤ_[p]) a b ▸ mul_dvd_mul hx hy

private lemma pow_dvd_pow_mul {x : ℤ_[p]} {a : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * a) ∣ x ^ m := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx m

private lemma pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ a) :
    (p : ℤ_[p]) ^ n ∣ x :=
  (pow_dvd_pow _ hn).trans hx

private lemma p_pow_not_dvd_sum {x y : ℤ_[p]} {n : ℕ} (hx : ¬ (p : ℤ_[p]) ^ n ∣ x)
    (hy : (p : ℤ_[p]) ^ n ∣ y) : ¬ (p : ℤ_[p]) ^ n ∣ x + y :=
  fun h => hx ((dvd_add_left hy).mp h)

private lemma valuation_add_exact {x y : ℤ_[p]} {k : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hx' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) (hy : (p : ℤ_[p]) ^ (k + 1) ∣ y) :
    (x + y).valuation = k :=
  valuation_exact_power (dvd_add hx (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 hy k.le_succ)) (p_pow_not_dvd_sum hx' hy)

private lemma valuation_mul_pow_unit {b c : ℤ_[p]} {j : ℕ} (hc : IsUnit c)
    (hb : (p : ℤ_[p]) ^ j ∣ b) (hb' : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ b) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * j) ∣ c * b ^ m ∧ ¬ (p : ℤ_[p]) ^ (m * j + 1) ∣ c * b ^ m := by
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  refine ⟨dvd_mul_of_dvd_right (pow_dvd_pow_mul hb m) c, ?_⟩
  rw [hc.dvd_mul_left, p_pow_dvd_iff_valuation_ge (pow_ne_zero m corollary_Q), PadicInt.valuation_pow,
    valuation_exact_power hb hb']
  omega

section norm_axiomatization_property

variable {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ n : ℕ}

private lemma b2_dvd_from_weights (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h₁ : n ≤ 2 * i₁)
    (h₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  obtain ⟨ha₁, ha₂, -, -, -⟩ := h
  rw [b₂]
  exact dvd_add (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_pow_mul ha₁ 2) h₁)
    (dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 ha₂ h₂) 4)

private lemma b4_dvd_from_weights (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h₄ : n ≤ i₄)
    (h₁₃ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  obtain ⟨ha₁, -, ha₃, h_a4_zero, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 h_a4_zero h₄) 2)
    (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd ha₁ ha₃) h₁₃)

private lemma b6_dvd_from_weights (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h₃ : n ≤ 2 * i₃)
    (h₆ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  obtain ⟨-, -, ha₃, -, a6_ne_zero_2⟩ := h
  rw [b₆]
  exact dvd_add (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_pow_mul ha₃ 2) h₃)
    (dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 a6_ne_zero_2 h₆) 4)

private lemma b8_dvd_from_weights (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h_weight_bound_10 : n ≤ 2 * i₁ + i₆)
    (h_bound_21 : n ≤ i₂ + i₆) (h_sum_bound_6 : n ≤ i₁ + i₃ + i₄) (h₂₃ : n ≤ i₂ + 2 * i₃) (h₄ : n ≤ 2 * i₄) :
    (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, h_a4_zero, a6_ne_zero_2⟩ := h
  rw [b₈, mul_assoc 4]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd (pow_dvd_pow_mul ha₁ 2) a6_ne_zero_2) h_weight_bound_10
  · exact dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd ha₂ a6_ne_zero_2) h_bound_21) 4
  · exact pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd (pow_dvd_mul_pow_dvd ha₁ ha₃) h_a4_zero) h_sum_bound_6
  · exact pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd ha₂ (pow_dvd_pow_mul ha₃ 2)) h₂₃
  · exact pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_pow_mul h_a4_zero 2) h₄

private lemma c4_dvd_p_from_b2_b4 {e f : ℕ} (h₂ : (p : ℤ_[p]) ^ (e + 1) ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ (f + 1) ∣ W.b₄) : (p : ℤ_[p]) ∣ W.c₄ := by
  rw [c₄]
  exact dvd_sub (dvd_pow ((dvd_pow_self _ e.succ_ne_zero).trans h₂) two_ne_zero)
    (dvd_mul_of_dvd_right ((dvd_pow_self _ f.succ_ne_zero).trans h₄) 24)

private lemma p_divides_a3_a4_a6_b2.weight_triple_one (h : p_divides_a3_a4_a6_b2 W) :
    divisibility_conditions W 0 0 1 1 1 := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  simp only [divisibility_conditions, pow_zero, one_dvd, pow_one, true_and]
  exact ⟨h₃, h₄, h₆⟩

end norm_axiomatization_property

section Discriminant

variable {W : WeierstrassCurve ℤ_[p]}

private lemma disc_valuation_eq_2j (hp : 5 ≤ p) {j e₂ e₄ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₆ : (p : ℤ_[p]) ^ j ∣ W.b₆) (log_six_nonneg : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₆)
    (q_pow_dvd_product : 2 * j + 1 ≤ 2 * e₂ + e₈) (h_cube_divides : 2 * j + 1 ≤ 3 * e₄) (h₂₄ : 2 * j + 1 ≤ e₂ + e₄ + j) :
    W.Δ.valuation = 2 * j := by
  have hu : IsUnit (-27 : ℤ_[p]) := (c_two_pow_three_pow_is_unit hp 0 3 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := valuation_mul_pow_unit hu h₆ log_six_nonneg 2
  have hΔ : W.Δ = -27 * W.b₆ ^ 2 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine valuation_add_exact hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd (pow_dvd_mul_pow_dvd h₂ h₄) h₆) h₂₄) 9
  · exact pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd (pow_dvd_pow_mul h₂ 2) h₈) q_pow_dvd_product
  · exact dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_pow_mul h₄ 3) h_cube_divides) 8

private lemma disc_valuation_eq_3j (hp : 5 ≤ p) {j e₂ e₆ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₄ : (p : ℤ_[p]) ^ j ∣ W.b₄) (witness_2 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₄)
    (q_pow_dvd_product : 3 * j + 1 ≤ 2 * e₂ + e₈) (h_pow_dvd : 3 * j + 1 ≤ 2 * e₆) (h_bound_21 : 3 * j + 1 ≤ e₂ + j + e₆) :
    W.Δ.valuation = 3 * j := by
  have hu : IsUnit (-8 : ℤ_[p]) := (c_two_pow_three_pow_is_unit hp 3 0 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := valuation_mul_pow_unit hu h₄ witness_2 3
  have hΔ : W.Δ = -8 * W.b₄ ^ 3 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine valuation_add_exact hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd (pow_dvd_mul_pow_dvd h₂ h₄) h₆) h_bound_21) 9
  · exact pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_mul_pow_dvd (pow_dvd_pow_mul h₂ 2) h₈) q_pow_dvd_product
  · exact dvd_mul_of_dvd_right (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_pow_mul h₆ 2) h_pow_dvd) 27

end Discriminant

private lemma p3_dvd_sq_implies_p2_dvd {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [p_pow_dvd_iff_valuation_ge (pow_ne_zero 2 hx), PadicInt.valuation_pow] at h
  rw [p_pow_dvd_iff_valuation_ge hx]
  omega

section Symbols

variable {W : WeierstrassCurve ℤ_[p]}

private lemma disc_valuation_two (hp : 5 ≤ p) (hW : kodaira_type_classification W .ctor_kodaira_type) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 2 := by
  obtain ⟨hc, a6_ne_zero_2⟩ := hW
  have h := hc.weight_triple_one
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_3 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := b4_dvd_from_weights h (by norm_num) (by norm_num)
  have coefficients_integral : (p : ℤ_[p]) ^ 1 ∣ W.b₆ := b6_dvd_from_weights h (by norm_num) (by norm_num)
  have coeff_integrality : (p : ℤ_[p]) ^ 1 ∣ W.b₈ :=
    b8_dvd_from_weights h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_weierstrass_b : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine p_pow_not_dvd_sum ?_ (pow_dvd_pow_mul h.2.2.1 2)
    rwa [(c_two_pow_three_pow_is_unit hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, disc_valuation_eq_2j hp (j := 1) hb₂ h_3 coeff_integrality coefficients_integral h_weierstrass_b
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma disc_valuation_three (hp : 5 ≤ p) (hW : kodaira_type_classification W .kodaira_type_2) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 3 := by
  obtain ⟨hc, a6_ne_zero_2, h_b_coeff⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_a4_zero, -⟩ := hc.weight_triple_one
  have h : divisibility_conditions W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_a4_zero, a6_ne_zero_2⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_3 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := b4_dvd_from_weights h (by norm_num) (by norm_num)
  have coefficients_integral : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := b6_dvd_from_weights h (by norm_num) (by norm_num)
  have coeff_integrality : (p : ℤ_[p]) ^ 2 ∣ W.b₈ :=
    b8_dvd_from_weights h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_not_sq_dvd : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    intro h₄
    apply h_b_coeff
    rw [← (c_two_pow_three_pow_is_unit hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left, b_relation]
    exact dvd_sub (pow_dvd_mul_pow_dvd hb₂ coefficients_integral) (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (pow_dvd_pow_mul h₄ 2) (by norm_num))
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, disc_valuation_eq_3j hp (j := 1) hb₂ coefficients_integral coeff_integrality h_3 h_not_sq_dvd
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma disc_valuation_four (hp : 5 ≤ p) (hW : kodaira_type_classification W .ctor_variant) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 4 := by
  obtain ⟨hc, a6_ne_zero_2, coeff_integrality, h_weierstrass_b⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_a4_zero, -⟩ := hc.weight_triple_one
  have h : divisibility_conditions W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_a4_zero, a6_ne_zero_2⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have coefficients_integral : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := b6_dvd_from_weights h (by norm_num) (by norm_num)
  have h_3 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    refine p3_dvd_sq_implies_p2_dvd ?_
    rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
    exact dvd_sub (pow_dvd_mul_pow_dvd hb₂ coefficients_integral) (dvd_mul_of_dvd_right coeff_integrality 4)
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, disc_valuation_eq_2j hp (j := 2) hb₂ h_3 coeff_integrality coefficients_integral h_weierstrass_b
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma c4_divisible_and_delta_valuation_6 (hp : 5 ≤ p) (hW : kodaira_type_classification W (.kodaira_type_n_2 0)) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 6 := by
  obtain ⟨h, hd⟩ := hW
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := id h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := b2_dvd_from_weights h (by norm_num) (by norm_num)
  have h_3 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := b4_dvd_from_weights h (by norm_num) (by norm_num)
  have hcd : (p : ℤ_[p]) ^ 6 ∣ weierstrass_discriminant_expr W :=
    ⟨c₂ ^ 2 * c₄ ^ 2 - 4 * c₄ ^ 3 - 4 * c₂ ^ 3 * c₆ + 18 * c₂ * c₄ * c₆ - 27 * c₆ ^ 2, by
      rw [weierstrass_discriminant_expr, h₂, h₄, h₆]
      ring⟩
  have h_prod_bound : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * weierstrass_discriminant_expr W :=
    ⟨-c₁ ^ 6 * c₆ * p ^ 2 + c₁ ^ 5 * c₃ * c₄ * p ^ 2 - c₁ ^ 4 * c₂ * c₃ ^ 2 * p ^ 2
      - 12 * c₁ ^ 4 * c₂ * c₆ * p + c₁ ^ 4 * c₄ ^ 2 * p + 8 * c₁ ^ 3 * c₂ * c₃ * c₄ * p
      + c₁ ^ 3 * c₃ ^ 3 * p ^ 2 + 36 * c₁ ^ 3 * c₃ * c₆ * p - 8 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * p
      - 48 * c₁ ^ 2 * c₂ ^ 2 * c₆ + 8 * c₁ ^ 2 * c₂ * c₄ ^ 2 - 30 * c₁ ^ 2 * c₃ ^ 2 * c₄ * p
      + 72 * c₁ ^ 2 * c₄ * c₆ + 16 * c₁ * c₂ ^ 2 * c₃ * c₄ + 36 * c₁ * c₂ * c₃ ^ 3 * p
      + 144 * c₁ * c₂ * c₃ * c₆ - 96 * c₁ * c₃ * c₄ ^ 2 - 16 * c₂ ^ 3 * c₃ ^ 2
      + 72 * c₂ * c₃ ^ 2 * c₄ - 27 * c₃ ^ 4 * p - 216 * c₃ ^ 2 * c₆, by
      rw [Δ, b₂, b₄, b₆, b₈, weierstrass_discriminant_expr, h₁, h₂, h₃, h₄, h₆]
      ring⟩
  obtain ⟨hx, hx'⟩ := valuation_mul_pow_unit (c_two_pow_three_pow_is_unit hp 4 0 (by norm_num) : IsUnit (16 : ℤ_[p]))
    hcd hd 1
  rw [one_mul, pow_one] at hx hx'
  rw [← add_sub_cancel (16 * weierstrass_discriminant_expr W) W.Δ]
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, valuation_add_exact hx hx' h_prod_bound⟩

private lemma c4_divisible_and_delta_valuation_8 (hp : 5 ≤ p) (hW : kodaira_type_classification W .kodaira_type_ctor) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 8 := by
  obtain ⟨h, h_weierstrass_b⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := b2_dvd_from_weights h (by norm_num) (by norm_num)
  have h_3 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := b4_dvd_from_weights h (by norm_num) (by norm_num)
  have coefficients_integral : (p : ℤ_[p]) ^ 4 ∣ W.b₆ := b6_dvd_from_weights h (by norm_num) (by norm_num)
  have coeff_integrality : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    b8_dvd_from_weights h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, disc_valuation_eq_2j hp (j := 4) hb₂ h_3 coeff_integrality coefficients_integral h_weierstrass_b
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma c4_divisible_and_delta_valuation_9 (hp : 5 ≤ p) (hW : kodaira_type_classification W .kodaira_type_intro) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 9 := by
  obtain ⟨h, h_witness_9⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := b2_dvd_from_weights h (by norm_num) (by norm_num)
  have h_3 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := b4_dvd_from_weights h (by norm_num) (by norm_num)
  have coefficients_integral : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := b6_dvd_from_weights h (by norm_num) (by norm_num)
  have coeff_integrality : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    b8_dvd_from_weights h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_not_sq_dvd : ¬ (p : ℤ_[p]) ^ 4 ∣ W.b₄ := by
    rw [b₄]
    refine p_pow_not_dvd_sum ?_ (pow_dvd_mul_pow_dvd h.1 h.2.2.1)
    rwa [(c_two_pow_three_pow_is_unit hp 1 0 (by norm_num) : IsUnit (2 : ℤ_[p])).dvd_mul_left]
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, disc_valuation_eq_3j hp (j := 3) hb₂ coefficients_integral coeff_integrality h_3 h_not_sq_dvd
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma c4_divisible_and_delta_valuation_10 (hp : 5 ≤ p) (hW : kodaira_type_classification W .kodaira_type_variant) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 10 := by
  obtain ⟨h, h_w_pair⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := b2_dvd_from_weights h (by norm_num) (by norm_num)
  have h_3 : (p : ℤ_[p]) ^ 4 ∣ W.b₄ := b4_dvd_from_weights h (by norm_num) (by norm_num)
  have coefficients_integral : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := b6_dvd_from_weights h (by norm_num) (by norm_num)
  have coeff_integrality : (p : ℤ_[p]) ^ 7 ∣ W.b₈ :=
    b8_dvd_from_weights h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_weierstrass_b : ¬ (p : ℤ_[p]) ^ 6 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine p_pow_not_dvd_sum ?_ (pow_dvd_pow_mul h.2.2.1 2)
    rwa [(c_two_pow_three_pow_is_unit hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨c4_dvd_p_from_b2_b4 hb₂ h_3, disc_valuation_eq_2j hp (j := 5) hb₂ h_3 coeff_integrality coefficients_integral h_weierstrass_b
    (by norm_num) (by norm_num) (by norm_num)⟩

end Symbols

theorem weierstrass_valuation_equals_kappa_plus_one : valuation_eq_kappa_plus_one := by
  intro p _ hp W κ hI h_witness_32 _ hW
  cases κ with
  | kodaira_type_n n => exact absurd rfl (hI n)
  | ctor_kodaira_type => exact disc_valuation_two hp hW
  | kodaira_type_2 => exact disc_valuation_three hp hW
  | ctor_variant => exact disc_valuation_four hp hW
  | kodaira_type_n_2 n =>
    cases n with
    | zero => exact c4_divisible_and_delta_valuation_6 hp hW
    | succ n => exact absurd rfl (h_witness_32 n)
  | kodaira_type_ctor => exact c4_divisible_and_delta_valuation_8 hp hW
  | kodaira_type_intro => exact c4_divisible_and_delta_valuation_9 hp hW
  | kodaira_type_variant => exact c4_divisible_and_delta_valuation_10 hp hW

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
