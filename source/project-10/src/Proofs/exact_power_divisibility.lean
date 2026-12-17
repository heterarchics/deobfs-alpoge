module
public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

section section_name_12

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma pow_dvd_mul (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma pow_dvd_mul_of_dvd_add_le (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_dvd_mul hx hy)

private lemma exact_pow_dvd_add_of_dvd_succ (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma exact_pow_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma pow_succ_dvd_pow_mul_iff (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma exact_pow_dvd_mul_add (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, boolean_component_weight⟩ := hy
  rw [pow_succ_dvd_pow_mul_iff hq] at hu boolean_component_weight
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    pow_succ_dvd_pow_mul_iff hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu boolean_component_weight⟩

end section_name_12

theorem b8_exact_power_divisibility_holds : b8_exact_power_divisibility := by
  intro p _ W n _ ⟨⟨h1, h2, h3, h4, reduction_coordinate_height_dichotomy⟩, h2'⟩ h_subsolution
  suffices h : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ from h
  rcases Nat.even_or_odd n with he | ho
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa [nondivisibility_condition_n, Nat.not_odd_iff_even.2 he] using h_subsolution
    obtain ⟨k, rfl⟩ := he
    have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
      dvd_sub (sq W.a₄ ▸ pow_dvd_mul_of_dvd_add_le (by omega) h4 h4)
        (pow_dvd_mul_of_dvd_add_le (by omega) (dvd_mul_of_dvd_right h2 4) reduction_coordinate_height_dichotomy)
    rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
        (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
    refine exact_pow_dvd_add_of_dvd_succ (exact_pow_dvd_neg_iff.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
    · exact pow_dvd_mul_of_dvd_add_le (by omega) (pow_dvd_mul h1 h1) reduction_coordinate_height_dichotomy
    · exact pow_dvd_mul_of_dvd_add_le (by omega) (pow_dvd_mul h1 h3) h4
    · exact pow_dvd_mul_of_dvd_add_le (by omega) h2 (pow_dvd_mul h3 h3)
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
      simpa [nondivisibility_condition_n, ho] using h_subsolution
    obtain ⟨k, rfl⟩ := ho
    have h_last_component_4 : (p : ℤ_[p]) ^ (2 * k + 1 + 3) ∣ W.b₆ := by
      rw [b₆, sq]
      exact dvd_add (pow_dvd_mul_of_dvd_add_le (by omega) h3 h3) (dvd_mul_of_dvd_right reduction_coordinate_height_dichotomy 4)
    have log_bound := exact_pow_dvd_mul_add PadicInt.prime_p ⟨h2, h2'⟩ ⟨h_last_component_4, ht⟩
    rw [show 1 + (2 * k + 1 + 3) = 2 * k + 1 + 4 by omega] at log_bound
    rw [show W.b₈ = W.a₂ * W.b₆ + (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ - W.a₄ * W.a₄) by
      rw [b₈, b₆]; ring]
    refine exact_pow_dvd_add_of_dvd_succ log_bound (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact pow_dvd_mul_of_dvd_add_le (by omega) (pow_dvd_mul h1 h1) reduction_coordinate_height_dichotomy
    · exact pow_dvd_mul_of_dvd_add_le (by omega) (pow_dvd_mul h1 h3) h4
    · exact pow_dvd_mul_of_dvd_add_le (by omega) h4 h4

end valuation_height_bounds_4
