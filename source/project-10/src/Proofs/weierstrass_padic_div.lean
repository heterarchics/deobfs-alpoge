module
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (h : l ≤ m) (hx : q ^ m ∣ x) : q ^ l ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma pow_dvd_mul_of_dvd_add_le (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 h (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma pow_dvd_pow_of_dvd_valuation_height_bounds_5 (hx : q ^ k ∣ x) (l : ℕ) : q ^ (k * l) ∣ x ^ l :=
  pow_mul q k l ▸ pow_dvd_pow_of_dvd hx l

end Divisibility

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {n k : ℕ} {x y : ℤ_[p]}

private lemma weierstrass_equation_expanded (h : W.toAffine.Equation x y) :
    y * (y + (W.a₁ * x + W.a₃)) = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff] at h
  linear_combination h

private lemma divisibility_step_a1x_a3_y (hD : p_adic_divisibility_lemma) (hW : type_n_condition W n)
    (h : W.toAffine.Equation x y) (hk : 1 ≤ k) (hk₃ : k + 1 ≤ (n + 4) / 2)
    (k_upper_bound_2 : 2 * k + 1 ≤ n + 3) (hx : (p : ℤ_[p]) ^ k ∣ x) :
    (p : ℤ_[p]) ^ (k + 1) ∣ W.a₁ * x + W.a₃ ∧ (p : ℤ_[p]) ^ (k + 1) ∣ y := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := hW
  have hc : (p : ℤ_[p]) ^ (k + 1) ∣ W.a₁ * x + W.a₃ :=
    (pow_dvd_mul_of_dvd_add_le (by omega) h₁ hx).add (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 hk₃ h₃)
  refine ⟨hc, hD p y _ k hc ?_⟩
  rw [weierstrass_equation_expanded h]
  exact (((pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (by omega) (pow_dvd_pow_of_dvd_valuation_height_bounds_5 hx 3)).add
    (pow_dvd_mul_of_dvd_add_le (by omega) h₂ (pow_dvd_pow_of_dvd_valuation_height_bounds_5 hx 2))).add
    (pow_dvd_mul_of_dvd_add_le (by omega) h₄ hx)).add (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 k_upper_bound_2 h₆)

private lemma divisibility_step_x (hD : p_adic_divisibility_lemma) (hW : type_n_condition W n)
    (h : W.toAffine.Equation x y) (hk : 2 ≤ k) (final_assembly_result : k + 1 ≤ (n + 3) / 2)
    (hx : (p : ℤ_[p]) ^ k ∣ x) : (p : ℤ_[p]) ^ (k + 1) ∣ x := by
  obtain ⟨hc, hy⟩ := divisibility_step_a1x_a3_y hD hW h (by omega) (by omega) (by omega) hx
  obtain ⟨⟨-, ⟨a, ha⟩, -, h₄, h₆⟩, h₂⟩ := hW
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hna : ¬ (p : ℤ_[p]) ∣ a := by
    rintro ⟨b, rfl⟩
    exact h₂ ⟨b, by rw [ha]; ring⟩
  have hax : (p : ℤ_[p]) ^ (2 * k + 2) ∣ W.a₂ * x ^ 2 := by
    have e : W.a₂ * x ^ 2 = y * (y + (W.a₁ * x + W.a₃)) - x ^ 3 - W.a₄ * x - W.a₆ := by
      rw [weierstrass_equation_expanded h]
      ring
    rw [e]
    exact (((pow_dvd_mul_of_dvd_add_le (by omega) hy (hy.add hc)).sub
      (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (by omega) (pow_dvd_pow_of_dvd_valuation_height_bounds_5 hx 3))).sub
      (pow_dvd_mul_of_dvd_add_le (by omega) h₄ hx)).sub (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (by omega) h₆)
  rw [ha, pow_one, mul_assoc, pow_succ', mul_dvd_mul_iff_left hp] at hax
  refine hD p x 0 k (dvd_zero _) ?_
  rw [add_zero, ← sq]
  exact PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ hna hax

theorem p_adic_divisibility_implies_points_divisibility : implies_divisibility_on_points := by
  rintro hD p _ W n hn hW x y ⟨h, hx, -⟩
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨hc, hy⟩ :=
    divisibility_step_a1x_a3_y hD hW h le_rfl (by omega) (by omega) (k := 1) (by rwa [pow_one])
  refine ⟨hy, ?_⟩
  obtain ⟨⟨-, -, -, h₄, h₆⟩, -⟩ := id hW
  have integral_point_val : (p : ℤ_[p]) ^ 4 ∣ x ^ 2 * (x + W.a₂) := by
    have e : x ^ 2 * (x + W.a₂) = y * (y + (W.a₁ * x + W.a₃)) - W.a₄ * x - W.a₆ := by
      rw [weierstrass_equation_expanded h]
      ring
    rw [e]
    exact ((pow_dvd_mul_of_dvd_add_le le_rfl hy (hy.add hc)).sub
      (pow_dvd_mul_of_dvd_add_le (k := 4) (l := 1) (by omega) h₄ (by rwa [pow_one]))).sub
      (pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 (by omega) h₆)
  obtain ⟨x', rfl⟩ := hx
  rw [show (p : ℤ_[p]) ^ 4 = p ^ 2 * p ^ 2 by ring,
    show (p * x') ^ 2 * (p * x' + W.a₂) = p ^ 2 * (x' ^ 2 * (p * x' + W.a₂)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp)] at integral_point_val
  by_cases hx' : (p : ℤ_[p]) ∣ x'
  · right
    have key : ∀ j, 2 + j ≤ (n + 3) / 2 → (p : ℤ_[p]) ^ (2 + j) ∣ p * x' := by
      intro j
      induction j with
      | zero => exact fun _ ↦ sq (p : ℤ_[p]) ▸ mul_dvd_mul_left _ hx'
      | succ j ih =>
        intro hj
        rw [← add_assoc]
        exact divisibility_step_x hD hW h (by omega) (by omega) (ih (by omega))
    have := key ((n + 3) / 2 - 2) (by omega)
    rwa [show 2 + ((n + 3) / 2 - 2) = (n + 3) / 2 by omega] at this
  · exact .inl (PadicInt.prime_p.pow_dvd_of_dvd_mul_left _
      (fun h' ↦ hx' (PadicInt.prime_p.dvd_of_dvd_pow h')) integral_point_val)

end valuation_height_bounds_4
