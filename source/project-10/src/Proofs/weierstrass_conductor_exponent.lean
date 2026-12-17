module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private theorem p_sq_divides_a6 (hW : divisibility_conditions W 1 1 1 1 1) {x y : ℤ_[p]}
    (hxy : is_reduction_mod_p_point W x y) : (p : ℤ_[p]) ^ 2 ∣ W.a₆ := by
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, -⟩ := hW
  obtain ⟨he, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hxy
  rw [Affine.equation_iff, show W.toAffine.a₆ = W.a₆ from rfl, h₁, h₂, h₃, h₄] at he
  exact Dvd.intro (y ^ 2 + p * a₁ * x * y + a₃ * y - p * x ^ 3 - p * a₂ * x ^ 2 - a₄ * x)
    (by linear_combination he)

private theorem p_cubed_divides_b8_plus_a4_sq (hW : divisibility_conditions W 1 1 1 1 1)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ + W.a₄ ^ 2 := by
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, -⟩ := hW
  obtain ⟨a₆, h₆⟩ := h₆
  rw [b₈, h₁, h₂, h₃, h₄, h₆]
  exact Dvd.intro (p * a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2) (by ring)

private theorem p_adic_valuation_lemma {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    (h : (p : ℤ_[p]) ^ 3 ∣ a ^ 2) : (p : ℤ_[p]) ^ 2 ∣ a := by
  obtain ⟨b, rfl⟩ := ha
  have hp : (p : ℤ_[p]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hb : (p : ℤ_[p]) ∣ b ^ 2 := by
    rw [show (p : ℤ_[p]) ^ 3 = p ^ 2 * p by ring, mul_pow] at h
    exact (mul_dvd_mul_iff_left hp).1 h
  obtain ⟨c, rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow hb
  exact Dvd.intro c (by ring)

private theorem condition_implies_valuation_height_bounds_5_2 (hW : divisibility_conditions W 1 1 1 1 1)
    (h : kodaira_type_classification W .kodaira_type_2) : pair_sum_divisibility_condition W Set.univ := by
  obtain ⟨-, h₆, h₈⟩ := h
  have h₄ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₄ := fun h₄ ↦ h₈ <| by
    have h_cube_divides : (p : ℤ_[p]) ^ 3 ∣ W.a₄ ^ 2 :=
      (pow_dvd_pow _ (by norm_num : 3 ≤ 4)).trans
        (by simpa [← pow_mul] using pow_dvd_pow_of_dvd h₄ 2)
    simpa using dvd_sub (p_cubed_divides_b8_plus_a4_sq hW h₆) h_cube_divides
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -, -⟩ := hW
  rintro - - - - ⟨-, ⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩ ⟨-, ⟨x₂, rfl⟩, ⟨y₂, rfl⟩⟩ - -
  refine ⟨1, ?_, fun hN ↦ h₄ ?_⟩
  · rw [h₁, h₃]
    exact Dvd.intro (y₁ + y₂ + p * a₁ * x₁ + a₃) (by ring)
  · obtain ⟨N, hN⟩ := hN
    rw [h₁, h₂] at hN
    exact Dvd.intro (N - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a₂ * (x₁ + x₂) - a₁ * y₂))
      (by linear_combination -hN)

private theorem condition_implies_valuation_height_bounds_5_3 (hW : divisibility_conditions W 1 1 1 1 1)
    (h : kodaira_type_classification W .ctor_variant) : uniform_x_divisibility_condition W Set.univ := by
  obtain ⟨-, h₆, h₈, coefficients_integral⟩ := h
  have h₄ : (p : ℤ_[p]) ^ 2 ∣ W.a₄ := p_adic_valuation_lemma (by simpa using hW.2.2.2.1)
    (by simpa using dvd_sub (p_cubed_divides_b8_plus_a4_sq hW h₆) h₈)
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -, -⟩ := hW
  obtain ⟨a₄, h₄⟩ := h₄
  refine ⟨1, fun x y ⟨he, hx, hy⟩ _ ↦ ⟨by simpa using hx, fun hF ↦ coefficients_integral ?_⟩⟩
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨F, hF⟩ := hF
  rw [Affine.equation_iff, show W.toAffine.a₆ = W.a₆ from rfl, h₁, h₂, h₃, h₄] at he
  rw [h₁, h₃] at hF
  rw [b₆, h₃]
  exact Dvd.intro
    (p * F ^ 2 - 4 * x ^ 3 - (p * a₁ ^ 2 + 4 * a₂) * x ^ 2 - 2 * (2 * a₄ + a₁ * a₃) * x)
    (by linear_combination 4 * he - (2 * (p * y) + p * a₁ * (p * x) + p * a₃ + p ^ 2 * F) * hF)

theorem main_result_reduction_type_conductor : reduction_type_to_conductor_small := by
  intro p _ W hW
  refine ⟨fun h ↦ ⟨[], [], by simp, by simp, fun x y hxy ↦ ?_, by simp⟩,
    fun h ↦ ⟨[Set.univ], [], by simpa using condition_implies_valuation_height_bounds_5_2 hW h, by simp,
      fun _ _ _ ↦ .inl ⟨_, List.mem_singleton_self _, trivial⟩, by simp⟩,
    fun h ↦ ⟨[], [Set.univ], by simp, by simpa using condition_implies_valuation_height_bounds_5_3 hW h,
      fun _ _ _ ↦ .inr ⟨_, List.mem_singleton_self _, trivial⟩, by simp⟩⟩
  exact (h.2 (p_sq_divides_a6 hW hxy)).elim

end valuation_height_bounds_4
