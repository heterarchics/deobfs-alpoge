module

public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private theorem padic_int_2_parity (x : ℤ_[2]) : ∃ y, x = 2 * y ∨ x = 2 * y + 1 := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
    (PadicInt.maximalIdeal_eq_span_p (p := 2) ▸ PadicInt.sub_zmodRepr_mem x)
  have hlt : x.zmodRepr < 2 := PadicInt.zmodRepr_lt_p x
  refine ⟨y, ?_⟩
  interval_cases h : x.zmodRepr
  · left; push_cast at hy; linear_combination -hy
  · right; push_cast at hy; linear_combination -hy

private theorem padic_int_to_zmod_pow_vanishes {k : ℕ} {x : ℤ_[2]} (h : (2 : ℤ_[2]) ^ k ∣ x) :
    PadicInt.toZModPow k x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact_mod_cast h

private theorem padic_int_divisibility_transfer {n j k : ℕ} {x y : ℤ_[2]} (h : (2 : ℤ_[2]) ^ n ∣ y)
    (hy : y = 2 ^ j * x) (hn : j + k ≤ n := by norm_num) : (2 : ℤ_[2]) ^ k ∣ x := by
  have h' := (pow_dvd_pow (2 : ℤ_[2]) hn).trans (hy ▸ h)
  rw [pow_add] at h'
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp h'

private theorem discriminant_not_div_four (a b c : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ^ 2 ∣ a ^ 2 * (2 * b + 1) ^ 2 - 2 * (2 * b + 1) ^ 3 - 8 * a ^ 3 * c +
      18 * a * (2 * b + 1) * c - 27 * c ^ 2 := by
  intro h
  have h := padic_int_to_zmod_pow_vanishes h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
  generalize PadicInt.toZModPow 2 a = x, PadicInt.toZModPow 2 b = y,
    PadicInt.toZModPow 2 c = z at h
  revert x y z
  decide

private theorem no_p10_divides_discriminant_for_type_2 : no_higher_power_divides_discriminant 2 .kodaira_type_2 10 := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨⟨h₃, h₄, -, h₂⟩, h₆, h₈⟩ hΔ
  simp only [Nat.cast_ofNat] at h₃ h₄ h₂ h₆ h₈ hΔ
  obtain ⟨γ, rfl⟩ := h₃
  obtain ⟨δ, rfl⟩ := h₄
  obtain ⟨ε, rfl⟩ := h₆
  obtain ⟨α, rfl | rfl⟩ := padic_int_2_parity a₁
  swap
  · have h := padic_int_to_zmod_pow_vanishes (k := 1) (x := (2 * α + 1) ^ 2 + 4 * a₂)
      (by rw [pow_one]; exact h₂)
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 α = x, PadicInt.toZModPow 1 a₂ = y at h
    revert x y
    decide
  obtain ⟨g, rfl | rfl⟩ := padic_int_2_parity γ
  swap
  · have h := padic_int_to_zmod_pow_vanishes (padic_int_divisibility_transfer (j := 4) (k := 1) hΔ
      (x := 4 * (α ^ 2 + a₂) ^ 2 * (δ + α * (2 * g + 1)) ^ 2 - 32 * (δ + α * (2 * g + 1)) ^ 3 -
        4 * (α ^ 2 + a₂) ^ 3 * ((2 * g + 1) ^ 2 + 4 * ε) +
        36 * (α ^ 2 + a₂) * (δ + α * (2 * g + 1)) * ((2 * g + 1) ^ 2 + 4 * ε) -
        27 * ((2 * g + 1) ^ 2 + 4 * ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 α = x, PadicInt.toZModPow 1 a₂ = y,
      PadicInt.toZModPow 1 δ = z, PadicInt.toZModPow 1 g = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide
  obtain ⟨d, rfl | rfl⟩ := padic_int_2_parity δ
  · exact h₈ ⟨2 * ((α ^ 2 + a₂) * (g ^ 2 + ε) - (d + α * g) ^ 2), by simp only [b₈]; ring⟩
  obtain ⟨t, ht | ht⟩ := padic_int_2_parity (α ^ 2 + a₂)
  · obtain rfl : a₂ = 2 * t - α ^ 2 := by linear_combination ht
    exact discriminant_not_div_four t (d + α * g) (g ^ 2     + ε)
      (padic_int_divisibility_transfer (j := 8) hΔ (by simp        only [Δ, b₂, b₄, b₆, b₈]; ring))
  · obtain rfl : a₂ = 2 * t + 1 - α ^ 2 := by linear_combination ht
    have h := padic_int_to_zmod_pow_vanishes (padic_int_divisibility_transfer                 (j := 6) (k := 1) hΔ
      (x := (2 * t + 1) ^ 2 * (2 * (d + α * g) + 1) ^ 2 - 8 * (2 * (d + α * g) + 1) ^ 3 -
        4 * (2 * t + 1) ^ 3 * (g ^ 2 + ε) +
        36 * (2 * t + 1) * (2 * (d + α * g) + 1) * (g ^ 2 + ε) - 108 * (g ^ 2 + ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 t = x, PadicInt.toZModPow 1 d = y,
      PadicInt.toZModPow 1 α = z, PadicInt.toZModPow 1 g = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide

private theorem no_p16_divides_discriminant_for_type_2 : no_higher_power_divides_discriminant 2 .kodaira_type_intro 16 := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, witness_2⟩ hΔ
  simp only [Nat.cast_ofNat, pow_one] at h₁ h₂ h₃ h₄ h₆ witness_2 hΔ
  obtain ⟨α, rfl⟩ := h₁
  obtain ⟨β, rfl⟩ := h₂
  obtain ⟨g, rfl⟩ := h₃
  obtain ⟨a, rfl⟩ := h₄
  obtain ⟨ε, rfl⟩ := h₆
  obtain ⟨e, rfl | rfl⟩ := padic_int_2_parity a
  · exact witness_2 ⟨e, by ring⟩
  obtain ⟨k, rfl | rfl⟩ := padic_int_2_parity α
  swap
  · have h := padic_int_to_zmod_pow_vanishes (padic_int_divisibility_transfer (j := 10) (k := 1) hΔ
      (x := ((2 * k + 1) ^ 2 + 4 * β) ^ 2 * (2 * e + 1 + (2 * k + 1) * g) ^ 2 -
        32 * (2 * e + 1 + (2 * k + 1) * g) ^ 3 - ((2 * k + 1) ^ 2 + 4 * β) ^ 3 * (g ^ 2 + 2 * ε) +
        36 * ((2 * k + 1) ^ 2 + 4 * β) * (2 * e + 1 + (2 * k + 1) * g) * (g ^ 2 + 2 * ε) -
        108 * (g ^ 2 + 2 * ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 k = x, PadicInt.toZModPow 1 β = y,
      PadicInt.toZModPow 1 e = z, PadicInt.toZModPow 1 g = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide
  obtain ⟨m, rfl | rfl⟩ := padic_int_2_parity g
  · exact discriminant_not_div_four (k ^ 2 + β) (e + 2 * k * m) (2 * m ^ 2 + ε)
      (padic_int_divisibility_transfer (j := 14) hΔ (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
  · have h := padic_int_to_zmod_pow_vanishes (padic_int_divisibility_transfer (j := 12) (k := 1) hΔ
      (x := 4 * (k ^ 2 + β) ^ 2 * (2 * e + 1 + 2 * k * (2 * m + 1)) ^ 2 -
        8 * (2 * e + 1 + 2 * k * (2 * m + 1)) ^ 3 -
        16 * (k ^ 2 + β) ^ 3 * ((2 * m + 1) ^ 2 + 2 * ε) +
        36 * (k ^ 2 + β) * (2 * e + 1 + 2 * k * (2 * m + 1)) * ((2 * m + 1) ^ 2 + 2 * ε) -
        27 * ((2 * m + 1) ^ 2 + 2 * ε) ^ 2)
      (by simp only [Δ, b₂, b₄, b₆, b₈]; ring))
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
    generalize PadicInt.toZModPow 1 k = x, PadicInt.toZModPow 1 β = y,
      PadicInt.toZModPow 1 e = z, PadicInt.toZModPow 1 m = u, PadicInt.toZModPow 1 ε = v at h
    revert x y z u v
    decide

theorem p2_base_cases_10_16_holds : p2_base_cases_10_16 :=
  ⟨no_p10_divides_discriminant_for_type_2, no_p16_divides_discriminant_for_type_2⟩

end valuation_height_bounds_4
