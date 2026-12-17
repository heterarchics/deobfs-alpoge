module
public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma pow_dvd_mul_of_dvd_add_le {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma q_div_c4 {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma power_q_div_discriminant {W : WeierstrassCurve R} (k₂ k₄ h_coord_height h_chain_inequality : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_coord_height ∣ W.b₆) (h₈ : q ^ h_chain_inequality ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + h_chain_inequality ∧ m ≤ k₄ * 3 ∧ m ≤ h_coord_height * 2 ∧ m ≤ k₂ + k₄ + h_coord_height) : q ^ m ∣ W.Δ := by
  obtain ⟨h_m_le_k2_double, h_m_le_k4_mul3, h_bound_48, h_degree_bound_6⟩ := hm
  have q_pow_dvd_product : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := pow_dvd_mul_of_dvd_add_le q (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₂ le_rfl) h₈ h_m_le_k2_double
  have q_pow_divides_product : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    pow_dvd_mul_of_dvd_add_le q (pow_dvd_mul_of_dvd_add_le q h₂ h₄ le_rfl) h₆ h_degree_bound_6
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 q_pow_dvd_product) ((pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₄ h_m_le_k4_mul3).mul_left 8))
    ((pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₆ h_bound_48).mul_left 27)) (q_pow_divides_product.mul_left 9)

end Divisibility

namespace weierstrass_curve_modular_arithmetic

variable {p : ℕ} [Fact p.Prime]

private lemma p_cubed_div_square_implies_p2_div {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have boolean_component_weight := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at boolean_component_weight
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma p_divides_a3_a4_a6_b2.p_divides_b4_b6_under_condition {W : WeierstrassCurve ℤ_[p]} (h : p_divides_a3_a4_a6_b2 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma p_divides_a3_a4_a6_b2.p_divides_b8_under_opaque_condition {W : WeierstrassCurve ℤ_[p]} (h : p_divides_a3_a4_a6_b2 W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma p2_div_b6 {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma divisibility_conditions.c4_dvd_p_from_b2_b4 {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : divisibility_conditions W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact q_div_c4 _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma divisibility_conditions.p_power_div_discriminant {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ h_coord_height h_chain_inequality : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (h_coord_height ≤ i₃ * 2 ∧ h_coord_height ≤ i₆) ∧
      h_chain_inequality ≤ i₁ * 2 + i₆ ∧ h_chain_inequality ≤ i₂ + i₆ ∧ h_chain_inequality ≤ i₁ + i₃ + i₄ ∧ h_chain_inequality ≤ i₂ + i₃ * 2 ∧ h_chain_inequality ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + h_chain_inequality ∧ m ≤ k₄ * 3 ∧ m ≤ h_coord_height * 2 ∧ m ≤ k₂ + k₄ + h_coord_height) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, h_arith, h_reduced_eq_holds, h_block_result⟩ := hk
  refine power_q_div_discriminant _ k₂ k₄ h_coord_height h_chain_inequality ?_ ?_ ?_ ?_ hm
  · exact dvd_add (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 _ h₁ e₁) ((pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h₂ e₂).mul_left 4)
  · exact dvd_add ((pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h₄ e₃).mul_left 2) (pow_dvd_mul_of_dvd_add_le _ h₁ h₃ e₄)
  · exact dvd_add (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 _ h₃ e₅) ((pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_dvd_add_le _ (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 _ h₁ le_rfl) h₆ e₇
    · exact (pow_dvd_mul_of_dvd_add_le _ h₂ h₆ e₈).mul_left 4
    · exact pow_dvd_mul_of_dvd_add_le _ (pow_dvd_mul_of_dvd_add_le _ h₁ h₃ le_rfl) h₄ h_arith
    · exact pow_dvd_mul_of_dvd_add_le _ h₂ (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 _ h₃ le_rfl) h_reduced_eq_holds
    · exact pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 _ h₄ h_block_result

end weierstrass_curve_modular_arithmetic

variable {p : ℕ} [Fact p.Prime]

theorem modular_form_weight_two : implication_valuation_bound_to_conductor_divisibility := by
  intro h_nonzero_points_sum p _ W κ hκ bound_add_diophantine_approximation_bounds_7
  cases κ with
  | kodaira_type_n n => exact absurd rfl (bound_add_diophantine_approximation_bounds_7 n)
  | ctor_kodaira_type =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.p_divides_b4_b6_under_condition
    refine ⟨q_div_c4 _ hc.2.2.2 h₄, power_q_div_discriminant _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | kodaira_type_2 =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨q_div_c4 _ hc.2.2.2 hc.p_divides_b4_b6_under_condition.1, power_q_div_discriminant _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.p_divides_b4_b6_under_condition.1) (p2_div_b6 hc.1 h₆)
      (by simpa using hc.p_divides_b8_under_opaque_condition) (by decide)⟩
  | ctor_variant =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have coefficients_integral := p2_div_b6 hc.1 h₆
    have h_3 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine p_cubed_div_square_implies_p2_div ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (pow_dvd_mul_of_dvd_add_le _ (by simpa using hc.2.2.2) coefficients_integral le_rfl) (h₈.mul_left 4)
    refine ⟨q_div_c4 _ hc.2.2.2 hc.p_divides_b4_b6_under_condition.1,
      power_q_div_discriminant _ 1 2 2 3 (by simpa using hc.2.2.2) h_3 coefficients_integral h₈ (by decide)⟩
  | kodaira_type_n_2 n =>
    cases n with
    | zero => exact ⟨hκ.1.c4_dvd_p_from_b2_b4 one_ne_zero two_ne_zero, hκ.1.p_power_div_discriminant 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.c4_dvd_p_from_b2_b4 one_ne_zero (by omega),
        (h_nonzero_points_sum p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | kodaira_type_ctor => exact ⟨hκ.1.c4_dvd_p_from_b2_b4 two_ne_zero three_ne_zero, hκ.1.p_power_div_discriminant 2 3 4 6
      (by decide) (by decide)⟩
  | kodaira_type_intro => exact ⟨hκ.1.c4_dvd_p_from_b2_b4 two_ne_zero three_ne_zero, hκ.1.p_power_div_discriminant 2 3 5 6
      (by decide) (by decide)⟩
  | kodaira_type_variant => exact ⟨hκ.1.c4_dvd_p_from_b2_b4 two_ne_zero four_ne_zero, hκ.1.p_power_div_discriminant 2 4 5 7
      (by decide) (by decide)⟩

end valuation_height_bounds_4
