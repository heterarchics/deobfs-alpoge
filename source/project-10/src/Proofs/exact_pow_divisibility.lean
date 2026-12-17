module
public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open weierstrass_curve_modular_arithmetic WeierstrassCurve

section section_name_12

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma pow_dvd_mul_of_dvd_add_le (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma exact_pow_dvd_add_of_dvd_succ (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma p_pow_not_dvd_sum (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (exact_pow_dvd_add_of_dvd_succ hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma exact_pow_dvd_mul_unit (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma exact_pow_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma b2_dvd_from_weights (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (pow_dvd_mul_of_dvd_add_le hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma b4_dvd_from_weights (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (pow_dvd_mul_of_dvd_add_le hij h₁ h₃)

private lemma b6_dvd_from_weights (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (pow_dvd_mul_of_dvd_add_le hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma b8_dvd_from_weights (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (pow_dvd_mul_of_dvd_add_le hij h₂ h₆) (pow_dvd_mul_of_dvd_add_le hl h₄ h₄)

private lemma b8_exact_valuation_from_b2b6_minus_b4sq (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, exact_pow_dvd_mul_unit hu] at h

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

private lemma cube_exact_valuation (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  exact_pow_dvd_mul_add hq hx (exact_pow_dvd_mul_add hq hx hx)

end section_name_12

private lemma three_is_prime_in_z3 : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma two_is_unit_in_z3 : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma four_is_unit_in_z3 : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using two_is_unit_in_z3.pow 2

private lemma eight_is_unit_in_z3 : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using two_is_unit_in_z3.pow 3

private lemma three_sq_dvd_nine_in_3_adics : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma three_cubed_divides_27_exact :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    pow_succ_dvd_pow_mul_iff three_is_prime_in_z3]
  exact ⟨dvd_mul_right _ _, three_is_prime_in_z3.not_dvd_one⟩

private lemma neg_27_sq_valuation {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  exact_pow_dvd_neg_iff.2 <|
    exact_pow_dvd_mul_add three_is_prime_in_z3 three_cubed_divides_27_exact (exact_pow_dvd_mul_add three_is_prime_in_z3 hx hx)

private lemma neg_8_cube_valuation {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  exact_pow_dvd_neg_iff.2 <|
    (exact_pow_dvd_mul_unit eight_is_unit_in_z3).2 (cube_exact_valuation three_is_prime_in_z3 hx)

private lemma neg_x_sq_y_valuation {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  exact_pow_dvd_neg_iff.2 <|
    exact_pow_dvd_mul_add three_is_prime_in_z3 (exact_pow_dvd_mul_add three_is_prime_in_z3 hx hx) hy

private lemma nine_xyz_divisibility {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  pow_dvd_mul_of_dvd_add_le hk three_sq_dvd_nine_in_3_adics
    (pow_dvd_mul_of_dvd_add_le le_rfl (pow_dvd_mul_of_dvd_add_le le_rfl hx hy) hz)

private lemma neg_x_sq_y_divisibility {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (pow_dvd_mul_of_dvd_add_le hk (pow_dvd_mul_of_dvd_add_le le_rfl hx hx) hy)

private lemma neg_8_cube_divisibility {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (pow_dvd_mul_of_dvd_add_le hk hx (pow_dvd_mul_of_dvd_add_le le_rfl hx hx)) 8)

private lemma neg_27_sq_divisibility {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (pow_dvd_mul_of_dvd_add_le hk three_cubed_divides_27_exact.1 (pow_dvd_mul_of_dvd_add_le le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma delta_expansion_b2_first : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma delta_expansion_b4_first : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma delta_expansion_b6_first : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma no_higher_power_divides_discriminant_p3_type12 : no_higher_power_divides_discriminant 3 .kodaira_type_ctor 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, log_six_nonneg⟩
  have hb₂ := b2_dvd_from_weights W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_3 := b4_dvd_from_weights W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have coefficients_integral : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨b6_dvd_from_weights W h₃ h₆ (by norm_num) le_rfl, log_six_nonneg⟩
  by_cases witness_2 : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have coeff_integrality := b8_dvd_from_weights W (k := 7) four_is_unit_in_z3 h₂' coefficients_integral.1 witness_2 (by norm_num) (by norm_num)
      rw [delta_expansion_b6_first]
      refine p_pow_not_dvd_sum (by norm_num) (neg_27_sq_valuation coefficients_integral)
        (dvd_add (dvd_add (neg_x_sq_y_divisibility h₂' coeff_integrality ?_) (neg_8_cube_divisibility witness_2 ?_))
          (nine_xyz_divisibility h₂' witness_2 coefficients_integral.1 ?_)) <;> norm_num
    · have coeff_integrality : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine b8_exact_valuation_from_b2b6_minus_b4sq W four_is_unit_in_z3 ?_
        rw [sub_eq_add_neg, sq]
        exact exact_pow_dvd_add_of_dvd_succ (exact_pow_dvd_mul_add three_is_prime_in_z3 ⟨hb₂, h₂'⟩ coefficients_integral)
          (dvd_neg.2 (pow_dvd_mul_of_dvd_add_le (by norm_num) witness_2 witness_2))
      rw [delta_expansion_b2_first]
      refine p_pow_not_dvd_sum (by norm_num) (neg_x_sq_y_valuation ⟨hb₂, h₂'⟩ coeff_integrality)
        (dvd_add (dvd_add (neg_8_cube_divisibility witness_2 ?_) (neg_27_sq_divisibility coefficients_integral.1 ?_))
          (nine_xyz_divisibility hb₂ witness_2 coefficients_integral.1 ?_)) <;> norm_num
  · have coeff_integrality := b8_dvd_from_weights W (k := 6) four_is_unit_in_z3 hb₂ coefficients_integral.1 h_3 (by norm_num) (by norm_num)
    rw [delta_expansion_b4_first]
    refine p_pow_not_dvd_sum (by norm_num) (neg_8_cube_valuation ⟨h_3, witness_2⟩)
      (dvd_add (dvd_add (neg_x_sq_y_divisibility hb₂ coeff_integrality ?_) (neg_27_sq_divisibility coefficients_integral.1 ?_))
        (nine_xyz_divisibility hb₂ h_3 coefficients_integral.1 ?_)) <;> norm_num

private lemma no_higher_power_divides_discriminant_p3_type13 : no_higher_power_divides_discriminant 3 .kodaira_type_intro 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, witness_2⟩
  have hb₂ := b2_dvd_from_weights W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_3 : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact exact_pow_dvd_add_of_dvd_succ ((exact_pow_dvd_mul_unit two_is_unit_in_z3).2 ⟨h₄, witness_2⟩)
      (pow_dvd_mul_of_dvd_add_le (by norm_num) h₁ h₃)
  have coefficients_integral := b6_dvd_from_weights W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have coeff_integrality := b8_dvd_from_weights W (k := 6) four_is_unit_in_z3 hb₂ coefficients_integral h_3.1 (by norm_num) (by norm_num)
  rw [delta_expansion_b4_first]
  refine p_pow_not_dvd_sum (by norm_num) (neg_8_cube_valuation h_3)
    (dvd_add (dvd_add (neg_x_sq_y_divisibility hb₂ coeff_integrality ?_) (neg_27_sq_divisibility coefficients_integral ?_))
      (nine_xyz_divisibility hb₂ h_3.1 coefficients_integral ?_)) <;> norm_num

private lemma no_higher_power_divides_discriminant_p3_type14 : no_higher_power_divides_discriminant 3 .kodaira_type_variant 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, log_six_nonneg⟩
  have hb₂ := b2_dvd_from_weights W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_3 := b4_dvd_from_weights W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have coefficients_integral : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact exact_pow_dvd_add_of_dvd_succ ((exact_pow_dvd_mul_unit four_is_unit_in_z3).2 ⟨h₆, log_six_nonneg⟩)
      (pow_dvd_mul_of_dvd_add_le (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have coeff_integrality := b8_dvd_from_weights W (k := 8) four_is_unit_in_z3 h₂' coefficients_integral.1 h_3 (by norm_num) (by norm_num)
    by_cases witness_2 : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [delta_expansion_b6_first]
      refine p_pow_not_dvd_sum (by norm_num) (neg_27_sq_valuation coefficients_integral)
        (dvd_add (dvd_add (neg_x_sq_y_divisibility h₂' coeff_integrality ?_) (neg_8_cube_divisibility witness_2 ?_))
          (nine_xyz_divisibility h₂' witness_2 coefficients_integral.1 ?_)) <;> norm_num
    · rw [delta_expansion_b4_first]
      refine p_pow_not_dvd_sum (by norm_num) (neg_8_cube_valuation ⟨h_3, witness_2⟩)
        (dvd_add (dvd_add (neg_x_sq_y_divisibility h₂' coeff_integrality ?_) (neg_27_sq_divisibility coefficients_integral.1 ?_))
          (nine_xyz_divisibility h₂' h_3 coefficients_integral.1 ?_)) <;> norm_num
  · have coeff_integrality : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine b8_exact_valuation_from_b2b6_minus_b4sq W four_is_unit_in_z3 ?_
      rw [sub_eq_add_neg, sq]
      exact exact_pow_dvd_add_of_dvd_succ (exact_pow_dvd_mul_add three_is_prime_in_z3 ⟨hb₂, h₂'⟩ coefficients_integral)
        (dvd_neg.2 (pow_dvd_mul_of_dvd_add_le (by norm_num) h_3 h_3))
    rw [delta_expansion_b2_first]
    refine p_pow_not_dvd_sum (by norm_num) (neg_x_sq_y_valuation ⟨hb₂, h₂'⟩ coeff_integrality)
      (dvd_add (dvd_add (neg_8_cube_divisibility h_3 ?_) (neg_27_sq_divisibility coefficients_integral.1 ?_))
        (nine_xyz_divisibility hb₂ h_3 coefficients_integral.1 ?_)) <;> norm_num

theorem p3_discriminant_base_cases_12_13_14 : p3_base_cases_12_13_14 :=
  ⟨no_higher_power_divides_discriminant_p3_type12, no_higher_power_divides_discriminant_p3_type13, no_higher_power_divides_discriminant_p3_type14⟩

end valuation_height_bounds_4
