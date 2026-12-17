module
public import Proofs.weierstrass_conductor_divisibility

public section

namespace valuation_height_bounds_4

open weierstrass_curve_modular_arithmetic WeierstrassCurve

private lemma three_is_prime_in_z3 : Prime (3 : ℤ_[3]) := by
  simpa using PadicInt.prime_p (p := 3)

private lemma three_adic_cancellation {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) {x : ℤ_[3]}
    (h : (3 : ℤ_[3]) ∣ c * x) : (3 : ℤ_[3]) ∣ x := by
  refine (three_is_prime_in_z3.dvd_or_dvd h).resolve_left fun hc' => hc ?_
  have := (PadicInt.pow_p_dvd_int_iff (p := 3) 1 c).mp (by simpa using hc')
  simpa using this

private lemma discriminant_expansion_3_adic (W : WeierstrassCurve ℤ_[3]) :
    4 * W.Δ = -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
      36 * W.b₂ * W.b₄ * W.b₆ := by
  rw [Δ]
  linear_combination (-W.b₂ ^ 2) * W.b_relation

private lemma discriminant_power_divisibility_3_adic {W : WeierstrassCurve ℤ_[3]} {x : ℤ_[3]} {k e : ℕ}
    (h : 4 * W.Δ = 3 ^ k * x) (hΔ : (3 : ℤ_[3]) ^ (k + e) ∣ W.Δ) : (3 : ℤ_[3]) ^ e ∣ x := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero k three_is_prime_in_z3.ne_zero), ← pow_add, ← h]
  exact dvd_mul_of_dvd_right hΔ 4

private lemma discriminant_not_div_by_27_case1 {β γ δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -3 * β ^ 2 * (β * δ - γ ^ 2) - 32 * γ ^ 3 - 36 * δ ^ 2 + 36 * β * γ * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨g, rfl⟩ : 3 ∣ γ := three_is_prime_in_z3.dvd_of_dvd_pow (n := 3) (three_adic_cancellation
    (c := 32) (by norm_num) ⟨-β ^ 2 * (β * δ - γ ^ 2) - 12 * δ ^ 2 + 12 * β * γ * δ - 9 * k,
      by push_cast; linear_combination -hk⟩)
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 4 * δ ^ 2 + 12 * β * g * δ - 3 * k,
        mul_left_cancel₀ three_is_prime_in_z3.ne_zero (by linear_combination -hk)⟩
    exact three_is_prime_in_z3.dvd_of_dvd_pow ((three_is_prime_in_z3.dvd_or_dvd h).resolve_right hδ)
  refine hδ (three_is_prime_in_z3.dvd_of_dvd_pow (n := 2) (three_adic_cancellation (c := 4) (by norm_num)
    ⟨-3 * b ^ 3 * δ + 9 * b ^ 2 * g ^ 2 - 32 * g ^ 3 + 12 * b * g * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma discriminant_not_div_by_81_case2 {β γ δ : ℤ_[3]} (hγ : ¬ 3 ∣ γ) :
    ¬ (3 : ℤ_[3]) ^ 4 ∣
      -9 * β ^ 3 * δ + 3 * β ^ 2 * γ ^ 2 - 32 * γ ^ 3 - 324 * δ ^ 2 + 108 * β * γ * δ := by
  rintro ⟨k, hk⟩
  exact hγ (three_is_prime_in_z3.dvd_of_dvd_pow (n := 3) (three_adic_cancellation (c := 32) (by norm_num)
    ⟨-3 * β ^ 3 * δ + β ^ 2 * γ ^ 2 - 108 * δ ^ 2 + 36 * β * γ * δ - 27 * k,
      by push_cast; linear_combination -hk⟩))

private lemma discriminant_not_div_by_27_case3 {β g δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -β ^ 3 * δ + 3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 36 * δ ^ 2 + 36 * β * g * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨β ^ 2 * g ^ 2 - 32 * g ^ 3 - 12 * δ ^ 2 + 12 * β * g * δ - 9 * k,
        by linear_combination -hk⟩
    exact three_is_prime_in_z3.dvd_of_dvd_pow ((three_is_prime_in_z3.dvd_or_dvd h).resolve_right hδ)
  obtain ⟨h, rfl⟩ : 3 ∣ g := three_is_prime_in_z3.dvd_of_dvd_pow (n := 3) (three_adic_cancellation
    (c := 32) (by norm_num) ⟨-3 * b ^ 3 * δ + 3 * b ^ 2 * g ^ 2 - 4 * δ ^ 2 + 12 * b * g * δ -
      3 * k, by push_cast; exact mul_left_cancel₀ three_is_prime_in_z3.ne_zero (by linear_combination -hk)⟩)
  refine hδ (three_is_prime_in_z3.dvd_of_dvd_pow (n := 2) (three_adic_cancellation (c := 4) (by norm_num)
    ⟨-b ^ 3 * δ + 9 * b ^ 2 * h ^ 2 - 96 * h ^ 3 + 12 * b * h * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma valuation_bound_3_6 : no_higher_power_divides_discriminant 3 .ctor_kodaira_type 6 := by
  intro W hW
  simp only [kodaira_type_classification, p_divides_a3_a4_a6_b2, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨β, h₂⟩⟩, a6_ne_zero_2⟩ := hW
  have hδ : ¬ (3 : ℤ_[3]) ∣ 3 * x₃ ^ 2 + 4 * x₆ := by
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := three_adic_cancellation (c := 4) (x := x₆) (by norm_num)
      ⟨k - x₃ ^ 2, by push_cast; linear_combination hk⟩
    exact a6_ne_zero_2 ⟨m, by rw [h₆]; ring⟩
  exact fun hΔ => discriminant_not_div_by_27_case1 (β := β) (γ := 2 * x₄ + W.a₁ * x₃) hδ
    (discriminant_power_divisibility_3_adic (k := 3) (by rw [discriminant_expansion_3_adic, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma valuation_bound_3_7 : no_higher_power_divides_discriminant 3 .kodaira_type_2 7 := by
  intro W hW
  simp only [kodaira_type_classification, p_divides_a3_a4_a6_b2, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, coeff_integrality⟩ := hW
  have hγ : ¬ (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    rintro ⟨g, hg⟩
    have h₈ : 4 * W.b₈ = 3 ^ 3 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) := by
      rw [b_relation, b₄, b₆, h₂, h₃, h₄, h₆]
      linear_combination (-9 * (2 * x₄ + W.a₁ * x₃ + 3 * g)) * hg
    exact coeff_integrality ⟨7 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) - W.b₈, by linear_combination 7 * h₈⟩
  exact fun hΔ => discriminant_not_div_by_81_case2 (β := β) (δ := x₃ ^ 2 + 4 * y₆) hγ
    (discriminant_power_divisibility_3_adic (k := 3) (by rw [discriminant_expansion_3_adic, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma valuation_bound_3_8 : no_higher_power_divides_discriminant 3 .ctor_variant 8 := by
  intro W hW
  simp only [kodaira_type_classification, p_divides_a3_a4_a6_b2, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, ⟨z, h₈⟩, coefficients_integral⟩ := hW
  have h_weierstrass_b : W.b₆ = 9 * (x₃ ^ 2 + 4 * y₆) := by
    rw [b₆, h₃, h₆]
    ring
  have hδ : ¬ (3 : ℤ_[3]) ∣ x₃ ^ 2 + 4 * y₆ := fun ⟨m, hm⟩ =>
    coefficients_integral ⟨m, by rw [h_weierstrass_b]; linear_combination 9 * hm⟩
  obtain ⟨g, hg⟩ : (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    refine three_is_prime_in_z3.dvd_of_dvd_pow (n := 2) ⟨β * (x₃ ^ 2 + 4 * y₆) - 4 * z, ?_⟩
    have := W.b_relation
    rw [b₄, h_weierstrass_b, h₂, h₃, h₄, h₈] at this
    exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination this)
  have h_3 : W.b₄ = 9 * g := by
    rw [b₄, h₃, h₄]
    linear_combination 3 * hg
  exact fun hΔ => discriminant_not_div_by_27_case3 (β := β) (g := g) hδ
    (discriminant_power_divisibility_3_adic (k := 5) (by rw [discriminant_expansion_3_adic, h_3, h_weierstrass_b, h₂]; ring) hΔ)

theorem p3_base_cases_6_7_8_holds : p3_base_cases_6_7_8 :=
  ⟨valuation_bound_3_6, valuation_bound_3_7, valuation_bound_3_8⟩

end valuation_height_bounds_4
