module
public import Proofs.monjoe_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private def poly_expression {S : Type*} [CommRing S] (ℓ c β g₀ x ω d₁ d₂ d₃ : S) : S :=
  (2 * d₁ * d₃ - 3 * d₂ ^ 2) * (x ^ 2 * (ℓ * x + c) ^ 2 * (ω ^ 2 * (ℓ * ω + c) ^ 2)) +
    d₁ ^ 4 * ((ℓ * ω) ^ 2 + β * (ℓ * ω) + g₀) * (x ^ 2 * (ℓ * x + c) ^ 2) -
    d₁ ^ 2 * ((ℓ * x) ^ 2 + β * (ℓ * x) + g₀) * (ω ^ 2 * (ℓ * ω + c) ^ 2)

private noncomputable def poly_expression_power_series {R : Type*} [CommRing R] (ℓ c β g₀ : R) (ω : R⟦X⟧) : R⟦X⟧ :=
  poly_expression (C ℓ) (C c) (C β) (C g₀) X ω (derivative ω) (derivative (derivative ω))
    (derivative (derivative (derivative ω)))

private def difference_coefficient_expression {S : Type*} [CommRing S] (ℓ c β g₀ x t w e p b₂ b₃ e₁ e₂ e₃ : S) : S :=
  (2 * (x ^ 2 * e₁ * b₃ + (p + t * e₁) * e₃) - 3 * e₂ * (2 * x * b₂ + t * e₂)) *
      ((ℓ * x + c) ^ 2 * (w + t * e) ^ 2 * (ℓ * x * (w + t * e) + c) ^ 2) +
    x ^ 2 * (2 * p * b₃ - 3 * b₂ ^ 2) * (ℓ * x + c) ^ 2 * e * (ℓ * x * (w + t * e + w) + c) *
      ((w + t * e) * (ℓ * x * (w + t * e) + c) + w * (ℓ * x * w + c)) +
    (ℓ * x + c) ^ 2 * (e₁ * ((p + t * e₁) ^ 3 + (p + t * e₁) ^ 2 * p + (p + t * e₁) * p ^ 2 +
      p ^ 3) *
      ((ℓ * (x * (w + t * e))) ^ 2 + β * (ℓ * (x * (w + t * e))) + g₀) +
      p ^ 4 * ℓ * x * e * (ℓ * x * (w + t * e + w) + β)) -
    ((ℓ * x) ^ 2 + β * (ℓ * x) + g₀) *
      (e₁ * (p + t * e₁ + p) * ((w + t * e) * (ℓ * x * (w + t * e) + c)) ^ 2 +
        p ^ 2 * e * (ℓ * x * (w + t * e + w) + c) *
          ((w + t * e) * (ℓ * x * (w + t * e) + c) + w * (ℓ * x * w + c)))

private theorem difference_factors_as_x2t {S : Type*} [CommRing S]
    (ℓ c β g₀ x t w e p b₂ b₃ e₁ e₂ e₃ D₂ D₃ : S)
    (h₂ : x ^ 2 * D₂ = x ^ 2 * b₂ + x * t * e₂) (h₃ : x ^ 3 * D₃ = x ^ 3 * b₃ + x * t * e₃) :
    poly_expression ℓ c β g₀ x (x * (w + t * e)) (p + t * e₁) D₂ D₃ -
        poly_expression ℓ c β g₀ x (x * w) p b₂ b₃ =
      x ^ 2 * t * difference_coefficient_expression ℓ c β g₀ x t w e p b₂ b₃ e₁ e₂ e₃ := by
  unfold poly_expression difference_coefficient_expression
  linear_combination
    (2 * (p + t * e₁) * x *
      ((ℓ * x + c) ^ 2 * (w + t * e) ^ 2 * (ℓ * x * (w + t * e) + c) ^ 2)) * h₃ +
    (-3 * (x ^ 2 * D₂ + x ^ 2 * b₂ + x * t * e₂) *
      ((ℓ * x + c) ^ 2 * (w + t * e) ^ 2 * (ℓ * x * (w + t * e) + c) ^ 2)) * h₂

variable {R : Type*} [CommRing R]

private theorem mul_X_derivative_pow (k : ℕ) (g : R⟦X⟧) :
    X * derivative (X ^ k * g) = X ^ k * ((k : R⟦X⟧) * g + X * derivative g) := by
  rcases k with _ | k
  · simp
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

private theorem derivative_pow_mul (m : ℕ) (e : R⟦X⟧) :
    derivative (X ^ (m + 1) * e) = X ^ m * (((m : R⟦X⟧) + 1) * e + X * derivative e) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem derivative_mul_X_valuation_height_bounds_5 (g : R⟦X⟧) : derivative (X * g) = g + X * derivative g := by
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul]
  ring

private theorem difference_divisibility_valuation_height_bounds_5 (ℓ c β g₀ : R) (w e : R⟦X⟧) (m : ℕ) :
    ∃ Q : R⟦X⟧, poly_expression_power_series ℓ c β g₀ (X * w + X ^ (m + 1) * e) - poly_expression_power_series ℓ c β g₀ (X * w) =
        X ^ (m + 2) * Q ∧
      (m ≠ 0 → constantCoeff Q = 2 * c ^ 2 * (m * (c ^ 2 * ((m + 1) * (m - 1)) + g₀)) *
        constantCoeff w ^ 3 * constantCoeff e) := by
  obtain ⟨p, hp⟩ : ∃ q : R⟦X⟧, q = derivative (X * w) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ q : R⟦X⟧, q = ((m : R⟦X⟧) + 1) * e + X * derivative e := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ q : R⟦X⟧, q = (m : R⟦X⟧) * e₁ + X * derivative e₁ := ⟨_, rfl⟩
  obtain ⟨e₃, h_e_def⟩ : ∃ q : R⟦X⟧, q = (m : R⟦X⟧) * e₂ + X * derivative e₂ - e₂ := ⟨_, rfl⟩
  have hd₁ : derivative (X * w + X ^ (m + 1) * e) = p + X ^ m * e₁ := by
    rw [map_add, derivative_pow_mul, hp, he₁]
  have hd₂ : X ^ 2 * derivative (p + X ^ m * e₁) = X ^ 2 * derivative p + X * X ^ m * e₂ := by
    rw [map_add, he₂]
    linear_combination X * mul_X_derivative_pow m e₁
  have hd₃ : X ^ 3 * derivative (derivative (p + X ^ m * e₁)) =
      X ^ 3 * derivative (derivative p) + X * X ^ m * e₃ := by
    have hg := mul_X_derivative_pow m e₁
    have h₁ := derivative_mul_X_valuation_height_bounds_5 (derivative (X ^ m * e₁))
    have h₂ := mul_X_derivative_pow m e₂
    rw [← he₂] at hg
    rw [hg] at h₁
    rw [map_add, map_add]
    linear_combination (-X ^ 2) * h₁ + X * h₂ - X * hg + (-X * X ^ m) * h_e_def
  refine ⟨difference_coefficient_expression (C ℓ) (C c) (C β) (C g₀) X (X ^ m) w e p (derivative p)
    (derivative (derivative p)) e₁ e₂ e₃, ?_, ?_⟩
  · have key := difference_factors_as_x2t (C ℓ) (C c) (C β) (C g₀) X (X ^ m) w e p (derivative p)
      (derivative (derivative p)) e₁ e₂ e₃ _ _ hd₂ hd₃
    have hφ : X * w + X ^ (m + 1) * e = X * (w + X ^ m * e) := by ring
    unfold poly_expression_power_series
    rw [hd₁, hφ, ← hp]
    linear_combination key
  · intro hm
    have hX : constantCoeff (X ^ m : R⟦X⟧) = 0 := by
      rw [map_pow, constantCoeff_X, zero_pow hm]
    have hp0 : constantCoeff p = constantCoeff w := by
      rw [hp, derivative_mul_X_valuation_height_bounds_5]; simp
    have h₁ : constantCoeff e₁ = ((m : R) + 1) * constantCoeff e := by
      rw [he₁]; simp
    have h₂ : constantCoeff e₂ = (m : R) * constantCoeff e₁ := by
      rw [he₂]; simp
    have h₃ : constantCoeff e₃ = (m : R) * constantCoeff e₂ - constantCoeff e₂ := by
      rw [h_e_def]; simp
    simp only [difference_coefficient_expression, map_add, map_mul, map_sub, map_pow, constantCoeff_C, constantCoeff_X,
      hX, hp0, h₃, h₂, h₁, map_ofNat]
    ring

private theorem j_invariant_zero_specialization {R : Type} [CommRing R] (φ : R⟦X⟧) :
    monjoe_power_series_expression ((0 : ℤ) : R) φ = poly_expression_power_series 1 (-1728) (-1968) 2654208 φ := by
  unfold monjoe_power_series_expression poly_expression_power_series poly_expression
  simp only [Int.cast_zero, map_zero, map_one, map_neg, map_ofNat, zero_add]
  ring

private theorem j_invariant_1728_specialization {R : Type} [CommRing R] (φ : R⟦X⟧) :
    monjoe_power_series_expression ((1728 : ℤ) : R) φ = poly_expression_power_series 1 1728 1488 2239488 φ := by
  unfold monjoe_power_series_expression poly_expression_power_series poly_expression
  simp only [Int.cast_ofNat, map_one, map_ofNat]
  ring

private theorem coeff_expansion (c β g₀ : R) (φ : R⟦X⟧) (m : ℕ) (hm : m ≠ 0)
    (h0 : constantCoeff φ = 0) :
    coeff (m + 1 + 1) (poly_expression_power_series 1 c β g₀ φ) =
      2 * c ^ 2 * (m * (c ^ 2 * ((m + 1) * (m - 1)) + g₀)) * coeff 1 φ ^ 3 * coeff (m + 1) φ +
        coeff (m + 1 + 1) (poly_expression_power_series 1 c β g₀ (trunc (m + 1) φ : R⟦X⟧)) := by
  have h_deg : ∀ k, coeff k (trunc (m + 1) φ : R⟦X⟧) = if k < m + 1 then coeff k φ else 0 :=
    fun k => by rw [Polynomial.coeff_coe, coeff_trunc]
  have height_of_finite_family_nonneg : constantCoeff (trunc (m + 1) φ : R⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, h_deg]
    simp only [show 0 < m + 1 by omega, ↓reduceIte, coeff_zero_eq_constantCoeff_apply, h0]
  obtain ⟨w, hw⟩ := X_dvd_iff.mpr height_of_finite_family_nonneg
  obtain ⟨e, he⟩ : X ^ (m + 1) ∣ φ - (trunc (m + 1) φ : R⟦X⟧) :=
    X_pow_dvd_iff.mpr fun k hk => by simp only [map_sub, h_deg, hk, ↓reduceIte, sub_self]
  have hφ : φ = X * w + X ^ (m + 1) * e := by rw [← hw, ← he]; ring
  obtain ⟨Q, hQ, one_minus_eps_commutes_with_ad⟩ := difference_divisibility_valuation_height_bounds_5 1 c β g₀ w e m
  have hw0 : constantCoeff w = coeff 1 φ := by
    have h1 := h_deg 1
    simp only [show 1 < m + 1 by omega, ↓reduceIte] at h1
    rw [hw, coeff_succ_X_mul] at h1
    rw [← coeff_zero_eq_constantCoeff_apply, h1]
  have he0 : constantCoeff e = coeff (m + 1) φ := by
    have h2 : coeff (m + 1) (φ - (trunc (m + 1) φ : R⟦X⟧)) = coeff (m + 1) φ := by
      simp only [map_sub, h_deg, lt_irrefl, ↓reduceIte, sub_zero]
    rw [he, mul_comm] at h2
    simpa using (coeff_mul_X_pow e (m + 1) 0).symm.trans (by simpa using h2)
  have h_x_le_qx : coeff (m + 1 + 1) (X ^ (m + 2) * Q) = constantCoeff Q := by
    rw [mul_comm]
    simpa using coeff_mul_X_pow Q (m + 2) 0
  have key : poly_expression_power_series 1 c β g₀ φ =
      poly_expression_power_series 1 c β g₀ (trunc (m + 1) φ : R⟦X⟧) + X ^ (m + 2) * Q := by
    rw [hw, ← hQ]
    conv_lhs => rw [hφ]
    ring
  rw [key, map_add, h_x_le_qx, one_minus_eps_commutes_with_ad hm, hw0, he0]
  ring

theorem monjoe_coefficient_recurrence_valuation_height_bounds_5_2 : monjoe_coefficient_recurrence_valuation_height_bounds_5_3 := by
  intro R _ j₀ φ N hj hN h0
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  rcases hj with rfl | rfl
  · rw [j_invariant_zero_specialization, j_invariant_zero_specialization, coeff_expansion _ _ _ φ m hm h0]
    unfold monjoe_coefficient_bound
    push_cast
    ring
  · rw [j_invariant_1728_specialization, j_invariant_1728_specialization, coeff_expansion _ _ _ φ m hm h0]
    unfold monjoe_coefficient_bound
    simp only [show (1728 : ℤ) ≠ 0 by norm_num, ↓reduceIte]
    push_cast
    ring

end valuation_height_bounds_4
