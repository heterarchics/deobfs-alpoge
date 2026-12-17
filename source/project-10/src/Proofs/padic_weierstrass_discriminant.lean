module

public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private theorem padic_dvd_iff_zmodpow_eq_zero (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]

private theorem padic_dvd_two_iff_zmod_one_eq_zero (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZModPow 1 x = 0 := by
  rw [← padic_dvd_iff_zmodpow_eq_zero, pow_one]

private theorem padic_int_parity (x : ℤ_[2]) :
    ∃ k, x = 2 * k ∨ x = 2 * k + 1 := by
  have h : ∀ z : ZMod (2 ^ 1), z = 0 ∨ z = 1 := by decide
  rcases h (PadicInt.toZModPow 1 x) with h | h
  · obtain ⟨k, hk⟩ := (padic_dvd_two_iff_zmod_one_eq_zero x).2 h
    exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ :=
      (padic_dvd_two_iff_zmod_one_eq_zero (x - 1)).2 (by rw [map_sub, map_one, h, sub_self])
    exact ⟨k, .inr (by rw [← hk, sub_add_cancel])⟩

private theorem two_does_not_divide_odd (k : ℤ_[2]) : ¬ (2 : ℤ_[2]) ∣ 2 * k + 1 := by
  rw [padic_dvd_two_iff_zmod_one_eq_zero]
  simp only [map_add, map_mul, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 k = a
  revert a
  decide

private theorem padic_dvd_shift_bound {j k n : ℕ} {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ^ k ∣ x)
    (hn : j + k ≤ n) : ¬ (2 : ℤ_[2]) ^ n ∣ 2 ^ j * x := by
  intro hx
  have := (pow_dvd_pow 2 hn).trans hx
  rw [pow_add] at this
  exact h ((mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).1 this)

private noncomputable def discriminant_polynomial_2adic (A B C : ℤ_[2]) : ℤ_[2] :=
  A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C + 18 * A * B * C - 27 * C ^ 2

private theorem discriminant_factorization_2adic (W : WeierstrassCurve ℤ_[2]) {α γ : ℤ_[2]} (h₁ : W.a₁ = 2 * α)
    (h₃ : W.a₃ = 2 * γ) :
    W.Δ = 2 ^ 4 * discriminant_polynomial_2adic (W.a₂ + α ^ 2) (W.a₄ + 2 * α * γ) (W.a₆ + γ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, discriminant_polynomial_2adic, h₁, h₃]
  ring

private theorem b6_formula_2adic (W : WeierstrassCurve ℤ_[2]) {γ : ℤ_[2]} (h₃ : W.a₃ = 2 * γ) :
    W.b₆ = 4 * (W.a₆ + γ ^ 2) := by
  simp only [b₆, h₃]
  ring

private theorem b8_formula_2adic (W : WeierstrassCurve ℤ_[2]) {α γ : ℤ_[2]} (h₁ : W.a₁ = 2 * α)
    (h₃ : W.a₃ = 2 * γ) :
    W.b₈ = 4 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - (W.a₄ + 2 * α * γ) ^ 2 := by
  simp only [b₈, h₁, h₃]
  ring

private theorem discr_poly_not_div_two (A b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 1 ∣ discriminant_polynomial_2adic A (2 * b) (2 * c + 1) := by
  rw [padic_dvd_iff_zmodpow_eq_zero]
  simp only [discriminant_polynomial_2adic, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 A = x
  generalize PadicInt.toZModPow 1 b = y
  generalize PadicInt.toZModPow 1 c = z
  revert x y z
  decide

private theorem discr_poly_not_div_sixteen (A b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 4 ∣ discriminant_polynomial_2adic A (2 * b) (2 * (2 * c + 1)) := by
  have h : discriminant_polynomial_2adic A (2 * b) (2 * (2 * c + 1)) = 2 ^ 2 * (A ^ 2 * b ^ 2 - 8 * b ^ 3 -
      2 * A ^ 3 * (2 * c + 1) + 18 * A * b * (2 * c + 1) - 27 * (2 * c + 1) ^ 2) := by
    simp only [discriminant_polynomial_2adic]
    ring
  rw [h]
  refine padic_dvd_shift_bound (k := 2) ?_ le_rfl
  rw [padic_dvd_iff_zmodpow_eq_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 2 A = x
  generalize PadicInt.toZModPow 2 b = y
  generalize PadicInt.toZModPow 2 c = z
  revert x y z
  decide

private theorem discr_poly_not_div_thirtytwo (a s t u : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 5 ∣ discriminant_polynomial_2adic (a ^ 2 + 2 * s) (4 * (a + 2 * t)) (4 * (2 * u + 1)) := by
  have h : discriminant_polynomial_2adic (a ^ 2 + 2 * s) (4 * (a + 2 * t)) (4 * (2 * u + 1)) =
      2 ^ 4 * ((a ^ 2 + 2 * s) ^ 2 * (a + 2 * t) ^ 2 - 16 * (a + 2 * t) ^ 3 -
        (a ^ 2 + 2 * s) ^ 3 * (2 * u + 1) + 18 * (a ^ 2 + 2 * s) * (a + 2 * t) * (2 * u + 1) -
        27 * (2 * u + 1) ^ 2) := by
    simp only [discriminant_polynomial_2adic]
    ring
  rw [h]
  refine padic_dvd_shift_bound (k := 1) ?_ le_rfl
  rw [padic_dvd_iff_zmodpow_eq_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  generalize PadicInt.toZModPow 1 a = w
  generalize PadicInt.toZModPow 1 s = x
  generalize PadicInt.toZModPow 1 t = y
  generalize PadicInt.toZModPow 1 u = z
  revert w x y z
  decide

private theorem b2_div_two_implies_a1_div_two {W : WeierstrassCurve ℤ_[2]} (h : (2 : ℤ_[2]) ∣ W.b₂) :
    (2 : ℤ_[2]) ∣ W.a₁ := by
  obtain ⟨k, hk | hk⟩ := padic_int_parity W.a₁
  · exact ⟨k, hk⟩
  · refine absurd h ?_
    rw [show W.b₂ = 2 * (2 * k ^ 2 + 2 * k + 2 * W.a₂) + 1 by simp only [b₂, hk]; ring]
    exact two_does_not_divide_odd _

private theorem no_higher_power_divides_discriminant_p2_type9 : no_higher_power_divides_discriminant 2 .ctor_kodaira_type 9 := by
  rintro W ⟨⟨h₃, h₄, h₆, h₂⟩, hn⟩
  simp only [Nat.cast_ofNat] at h₃ h₄ h₆ h₂ hn ⊢
  obtain ⟨α, h₁⟩ := b2_div_two_implies_a1_div_two h₂
  obtain ⟨γ, h₃⟩ := h₃
  obtain ⟨δ, h₄⟩ := h₄
  obtain ⟨ε, h₆⟩ := h₆
  obtain ⟨e, he | he⟩ := padic_int_parity ε
  · exact absurd ⟨e, by rw [h₆, he]; ring⟩ hn
  rw [discriminant_factorization_2adic W h₁ h₃, h₄, h₆, he]
  obtain ⟨g, hg | hg⟩ := padic_int_parity γ
  · subst hg
    refine padic_dvd_shift_bound (k := 4) ?_ (by norm_num)
    convert discr_poly_not_div_sixteen (W.a₂ + α ^ 2) (δ + 2 * α * g) (e + g ^ 2) using 3 <;>
      ring
  · subst hg
    refine padic_dvd_shift_bound (k := 1) ?_ (by norm_num)
    convert discr_poly_not_div_two (W.a₂ + α ^ 2) (δ + α * (2 * g + 1))
      (2 * e + 1 + 2 * g ^ 2 + 2 * g) using 3 <;> ring

private theorem no_higher_power_divides_discriminant_p2_type11 : no_higher_power_divides_discriminant 2 .ctor_variant 11 := by
  rintro W ⟨⟨h₃, -, -, h₂⟩, -, h₈, h₆⟩
  simp only [Nat.cast_ofNat] at h₃ h₂ h₈ h₆ ⊢
  obtain ⟨α, h₁⟩ := b2_div_two_implies_a1_div_two h₂
  obtain ⟨γ, h₃⟩ := h₃
  rw [b6_formula_2adic W h₃] at h₆
  rw [b8_formula_2adic W h₁ h₃] at h₈
  obtain ⟨c, hc | hc⟩ := padic_int_parity (W.a₆ + γ ^ 2)
  · exact absurd ⟨c, by rw [hc]; ring⟩ h₆
  obtain ⟨b, hb | hb⟩ := padic_int_parity (W.a₄ + 2 * α * γ)
  · rw [discriminant_factorization_2adic W h₁ h₃, hb, hc]
    exact padic_dvd_shift_bound (discr_poly_not_div_two _ b c) (by norm_num)
  · refine absurd ((dvd_pow_self 2 three_ne_zero).trans h₈) ?_
    rw [hb, show 4 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - (2 * b + 1) ^ 2 =
      2 * (2 * (W.a₂ + α ^ 2) * (W.a₆ + γ ^ 2) - 2 * b ^ 2 - 2 * b - 1) + 1 by ring]
    exact two_does_not_divide_odd _

private theorem no_higher_power_divides_discriminant_p2_type15 : no_higher_power_divides_discriminant 2 .kodaira_type_ctor 15 := by
  rintro W ⟨⟨⟨α, h₁⟩, ⟨β, h₂⟩, ⟨γ, h₃⟩, ⟨δ, h₄⟩, ⟨ε, h₆⟩⟩, hb⟩
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₆ hb ⊢
  obtain ⟨g, hg | hg⟩ := padic_int_parity γ
  · refine absurd ⟨2 * g ^ 2 + 2 * ε, ?_⟩ hb
    simp only [b₆, h₃, h₆, hg]
    ring
  subst hg
  rw [discriminant_factorization_2adic W (α := α) (γ := 2 * (2 * g + 1)) (by rw [h₁, pow_one]) (by rw [h₃]; ring),
    h₂, h₄, h₆]
  refine padic_dvd_shift_bound (k := 5) ?_ (by norm_num)
  convert discr_poly_not_div_thirtytwo α (2 * β) (δ + α * g) (2 * ε + 2 * g ^ 2 + 2 * g)
    using 3 <;> ring

theorem p2_base_cases_9_11_15_valuation_height_bounds_5_3 : p2_base_cases_9_11_15_valuation_height_bounds_5_2 :=
  ⟨no_higher_power_divides_discriminant_p2_type9, no_higher_power_divides_discriminant_p2_type11, no_higher_power_divides_discriminant_p2_type15⟩

end valuation_height_bounds_4
