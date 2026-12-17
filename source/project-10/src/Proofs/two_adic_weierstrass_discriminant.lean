module

public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve PadicInt

private theorem two_adic_parity (x : ℤ_[2]) :
    ∃ y, x = 2 * y ∨ x = 2 * y + 1 := by
  obtain ⟨n, hn, hx⟩ := exists_mem_range x
  rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, ?_⟩
  interval_cases n
  · exact Or.inl (by push_cast at hy; linear_combination hy)
  · exact Or.inr (by push_cast at hy; linear_combination hy)

private theorem two_adic_unit_not_div_by_four {x : ℤ_[2]} (hx : toZModPow 2 x ≠ 0) :
    ¬ (2 : ℤ_[2]) ^ 2 ∣ x := by
  intro h
  apply hx
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
  exact_mod_cast h

private theorem two_adic_exact_divisibility {Δ X : ℤ_[2]} {j e : ℕ} (he : j + 2 ≤ e)
    (hΔ : Δ = 2 ^ j * X) (hX : toZModPow 2 X ≠ 0) : ¬ (2 : ℤ_[2]) ^ e ∣ Δ := by
  intro h
  refine two_adic_unit_not_div_by_four hX
    ((mul_dvd_mul_iff_left (pow_ne_zero j (two_ne_zero' ℤ_[2]))).1 ?_)
  rw [← pow_add, ← hΔ]
  exact (pow_dvd_pow 2 he).trans h

private theorem two_mul_toZModPow_ne_zero {x : ℤ_[2]} (hx : ¬ 2 ∣ x) :
    2 * toZModPow 2 x ≠ 0 := by
  intro h
  apply hx
  rw [← map_ofNat (toZModPow 2) 2, ← map_mul, ← RingHom.mem_ker, ker_toZModPow,
    Ideal.mem_span_singleton] at h
  push_cast at h
  exact (mul_dvd_mul_iff_left (two_ne_zero' ℤ_[2])).1 (by simpa [pow_two] using h)

private theorem weierstrass_discriminant_scaled_v1 (α β γ δ ε : ℤ_[2]) :
    (⟨2 * α, 2 * β, 2 ^ 2 * γ, 2 ^ 2 * δ, 2 ^ 3 * ε⟩ : WeierstrassCurve ℤ_[2]).Δ =
      2 ^ 8 * ((α ^ 2 + 2 * β) ^ 2 * (δ + α * γ) ^ 2 - 16 * (δ + α * γ) ^ 3
        - (α ^ 2 + 2 * β) ^ 3 * (γ ^ 2 + 2 * ε)
        + 18 * (α ^ 2 + 2 * β) * (δ + α * γ) * (γ ^ 2 + 2 * ε) - 27 * (γ ^ 2 + 2 * ε) ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem zmod4_discriminant_nonzero_case1 : ∀ a b c d e : ZMod 4,
    2 * (b ^ 2 * d ^ 2 - 4 * d ^ 3 - 4 * b ^ 3 * e + 18 * b * d * e - 27 * e ^ 2) ≠ 0 →
      ((2 * a + 1) ^ 2 + 2 * b) ^ 2 * (d + (2 * a + 1) * c) ^ 2 - 16 * (d + (2 * a + 1) * c) ^ 3
        - ((2 * a + 1) ^ 2 + 2 * b) ^ 3 * (c ^ 2 + 2 * e)
        + 18 * ((2 * a + 1) ^ 2 + 2 * b) * (d + (2 * a + 1) * c) * (c ^ 2 + 2 * e)
        - 27 * (c ^ 2 + 2 * e) ^ 2 ≠ 0 := by
  decide

private theorem zmod4_discriminant_nonzero_case2 : ∀ a b c d e : ZMod 4,
    ((2 * a) ^ 2 + 2 * b) ^ 2 * (d + 2 * a * (2 * c + 1)) ^ 2 - 16 * (d + 2 * a * (2 * c + 1)) ^ 3
      - ((2 * a) ^ 2 + 2 * b) ^ 3 * ((2 * c + 1) ^ 2 + 2 * e)
      + 18 * ((2 * a) ^ 2 + 2 * b) * (d + 2 * a * (2 * c + 1)) * ((2 * c + 1) ^ 2 + 2 * e)
      - 27 * ((2 * c + 1) ^ 2 + 2 * e) ^ 2 ≠ 0 := by
  decide

private theorem zmod4_discriminant_nonzero_case3 : ∀ a b c d e : ZMod 4,
    2 * (b ^ 2 * d ^ 2 - 4 * d ^ 3 - 4 * b ^ 3 * e + 18 * b * d * e - 27 * e ^ 2) ≠ 0 →
      (2 * a ^ 2 + b) ^ 2 * (d + 4 * a * c) ^ 2 - 4 * (d + 4 * a * c) ^ 3
        - 4 * (2 * a ^ 2 + b) ^ 3 * (2 * c ^ 2 + e)
        + 18 * (2 * a ^ 2 + b) * (d + 4 * a * c) * (2 * c ^ 2 + e)
        - 27 * (2 * c ^ 2 + e) ^ 2 ≠ 0 := by
  decide

private theorem no_p13_divides_discriminant_p2_type0 : no_higher_power_divides_discriminant 2 (.kodaira_type_n_2 0) 13 := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hd⟩
  simp only [Nat.cast_ofNat, pow_one] at h₁ h₂ h₃ h₄ h₆ hd ⊢
  obtain ⟨α, rfl⟩ := h₁
  obtain ⟨β, rfl⟩ := h₂
  obtain ⟨γ, rfl⟩ := h₃
  obtain ⟨δ, rfl⟩ := h₄
  obtain ⟨ε, rfl⟩ := h₆
  have hb : ¬ 2 ∣ β ^ 2 * δ ^ 2 - 4 * δ ^ 3 - 4 * β ^ 3 * ε + 18 * β * δ * ε - 27 * ε ^ 2 :=
    fun ⟨k, hk⟩ ↦ hd ⟨k, by simp only [weierstrass_discriminant_expr]; linear_combination 2 ^ 6 * hk⟩
  have key := two_mul_toZModPow_ne_zero hb
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at key
  rw [weierstrass_discriminant_scaled_v1]
  obtain ⟨a, rfl | rfl⟩ := two_adic_parity α
  · obtain ⟨c, rfl | rfl⟩ := two_adic_parity γ
    · refine two_adic_exact_divisibility (j := 10) (X := (2 * a ^ 2 + β) ^ 2 * (δ + 4 * a * c) ^ 2
        - 4 * (δ + 4 * a * c) ^ 3 - 4 * (2 * a ^ 2 + β) ^ 3 * (2 * c ^ 2 + ε)
        + 18 * (2 * a ^ 2 + β) * (δ + 4 * a * c) * (2 * c ^ 2 + ε) - 27 * (2 * c ^ 2 + ε) ^ 2)
        (by norm_num) (by ring) ?_
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      exact zmod4_discriminant_nonzero_case3 _ _ _ _ _ key
    · refine two_adic_exact_divisibility (by norm_num) rfl ?_
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
      exact zmod4_discriminant_nonzero_case2 _ _ _ _ _
  · refine two_adic_exact_divisibility (by norm_num) rfl ?_
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    exact zmod4_discriminant_nonzero_case1 _ _ _ _ _ key

private theorem weierstrass_discriminant_scaled_v2 (α β γ δ ε : ℤ_[2]) :
    (⟨2 * α, 2 ^ 2 * β, 2 ^ 3 * γ, 2 ^ 4 * δ, 2 ^ 5 * ε⟩ : WeierstrassCurve ℤ_[2]).Δ =
      2 ^ 10 * ((α ^ 2 + 4 * β) ^ 2 * (2 * δ + α * γ) ^ 2 - 32 * (2 * δ + α * γ) ^ 3
        - (α ^ 2 + 4 * β) ^ 3 * (γ ^ 2 + 2 * ε)
        + 36 * (α ^ 2 + 4 * β) * (2 * δ + α * γ) * (γ ^ 2 + 2 * ε)
        - 108 * (γ ^ 2 + 2 * ε) ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem zmod4_discriminant_nonzero_case4 : ∀ a b c d e : ZMod 4,
    ((2 * a + 1) ^ 2 + 4 * b) ^ 2 * (2 * d + (2 * a + 1) * c) ^ 2
      - 32 * (2 * d + (2 * a + 1) * c) ^ 3
      - ((2 * a + 1) ^ 2 + 4 * b) ^ 3 * (c ^ 2 + 2 * (2 * e + 1))
      + 36 * ((2 * a + 1) ^ 2 + 4 * b) * (2 * d + (2 * a + 1) * c) * (c ^ 2 + 2 * (2 * e + 1))
      - 108 * (c ^ 2 + 2 * (2 * e + 1)) ^ 2 ≠ 0 := by
  decide

private theorem zmod4_discriminant_nonzero_case5 : ∀ a b c d e : ZMod 4,
    16 * (a ^ 2 + b) ^ 2 * (d + a * (2 * c + 1)) ^ 2 - 64 * (d + a * (2 * c + 1)) ^ 3
      - 16 * (a ^ 2 + b) ^ 3 * ((2 * c + 1) ^ 2 + 2 * (2 * e + 1))
      + 72 * (a ^ 2 + b) * (d + a * (2 * c + 1)) * ((2 * c + 1) ^ 2 + 2 * (2 * e + 1))
      - 27 * ((2 * c + 1) ^ 2 + 2 * (2 * e + 1)) ^ 2 ≠ 0 := by
  decide

private theorem zmod4_discriminant_nonzero_case6 : ∀ a b c d e : ZMod 4,
    4 * (a ^ 2 + b) ^ 2 * (d + 2 * a * c) ^ 2 - 16 * (d + 2 * a * c) ^ 3
      - 8 * (a ^ 2 + b) ^ 3 * (2 * c ^ 2 + (2 * e + 1))
      + 36 * (a ^ 2 + b) * (d + 2 * a * c) * (2 * c ^ 2 + (2 * e + 1))
      - 27 * (2 * c ^ 2 + (2 * e + 1)) ^ 2 ≠ 0 := by
  decide

private theorem no_p17_divides_discriminant_p2_opaque_type : no_higher_power_divides_discriminant 2 .kodaira_type_variant 17 := by
  rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hd⟩
  simp only [Nat.cast_ofNat, pow_one] at h₁ h₂ h₃ h₄ h₆ hd ⊢
  obtain ⟨α, rfl⟩ := h₁
  obtain ⟨β, rfl⟩ := h₂
  obtain ⟨γ, rfl⟩ := h₃
  obtain ⟨δ, rfl⟩ := h₄
  obtain ⟨ε, rfl⟩ := h₆
  obtain ⟨e, rfl | rfl⟩ := two_adic_parity ε
  · exact absurd ⟨e, by ring⟩ hd
  rw [weierstrass_discriminant_scaled_v2]
  obtain ⟨a, rfl | rfl⟩ := two_adic_parity α
  · obtain ⟨c, rfl | rfl⟩ := two_adic_parity γ
    · refine two_adic_exact_divisibility (j := 14) (X := 4 * (a ^ 2 + β) ^ 2 * (δ + 2 * a * c) ^ 2
        - 16 * (δ + 2 * a * c) ^ 3 - 8 * (a ^ 2 + β) ^ 3 * (2 * c ^ 2 + (2 * e + 1))
        + 36 * (a ^ 2 + β) * (δ + 2 * a * c) * (2 * c ^ 2 + (2 * e + 1))
        - 27 * (2 * c ^ 2 + (2 * e + 1)) ^ 2) (by norm_num) (by ring) ?_
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
      exact zmod4_discriminant_nonzero_case6 _ _ _ _ _
    · refine two_adic_exact_divisibility (j := 12)
        (X := 16 * (a ^ 2 + β) ^ 2 * (δ + a * (2 * c + 1)) ^ 2 - 64 * (δ + a * (2 * c + 1)) ^ 3
        - 16 * (a ^ 2 + β) ^ 3 * ((2 * c + 1) ^ 2 + 2 * (2 * e + 1))
        + 72 * (a ^ 2 + β) * (δ + a * (2 * c + 1)) * ((2 * c + 1) ^ 2 + 2 * (2 * e + 1))
        - 27 * ((2 * c + 1) ^ 2 + 2 * (2 * e + 1)) ^ 2) (by norm_num) (by ring) ?_
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
      exact zmod4_discriminant_nonzero_case5 _ _ _ _ _
  · refine two_adic_exact_divisibility (by norm_num) rfl ?_
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    exact zmod4_discriminant_nonzero_case4 _ _ _ _ _

theorem p2_discriminant_base_cases_13_17 : p2_base_cases_13_17 :=
  ⟨no_p13_divides_discriminant_p2_type0, no_p17_divides_discriminant_p2_opaque_type⟩

end valuation_height_bounds_4
