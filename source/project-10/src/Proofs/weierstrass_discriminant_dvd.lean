module
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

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

private lemma power_q_div_discriminant {W : WeierstrassCurve R} {k₂ k₄ h_coord_height h_chain_inequality m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_coord_height ∣ W.b₆) (h₈ : q ^ h_chain_inequality ∣ W.b₈)
    (h_m_le_k2_double : m ≤ k₂ * 2 + h_chain_inequality) (h_m_le_k4_mul3 : m ≤ k₄ * 3) (h_bound_48 : m ≤ h_coord_height * 2) (h_degree_bound_6 : m ≤ k₂ + k₄ + h_coord_height) :
    q ^ m ∣ W.Δ := by
  have q_pow_dvd_product : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := pow_dvd_mul_of_dvd_add_le q (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₂ le_rfl) h₈ h_m_le_k2_double
  have pow_dvd_b4_cubed : q ^ m ∣ W.b₄ ^ 3 := pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₄ h_m_le_k4_mul3
  have h_pow_dvd : q ^ m ∣ W.b₆ ^ 2 := pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₆ h_bound_48
  have q_pow_divides_product : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    pow_dvd_mul_of_dvd_add_le q (pow_dvd_mul_of_dvd_add_le q h₂ h₄ le_rfl) h₆ h_degree_bound_6
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 q_pow_dvd_product) (pow_dvd_b4_cubed.mul_left 8)) (h_pow_dvd.mul_left 27))
    (q_pow_divides_product.mul_left 9)

private lemma discriminant_dvd_q6_minimal {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine power_q_div_discriminant q (k₂ := 1) (k₄ := 2) (h_coord_height := 3) (h_chain_inequality := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (pow_dvd_mul_of_dvd_add_le q h₁ h₃ (by norm_num))
  · exact dvd_add (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_dvd_add_le q (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₁ le_rfl) h₆ (by norm_num)
    · exact (pow_dvd_mul_of_dvd_add_le q h₂ h₆ (by norm_num)).mul_left 4
    · exact pow_dvd_mul_of_dvd_add_le q (pow_dvd_mul_of_dvd_add_le q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact pow_dvd_mul_of_dvd_add_le q h₂ (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₃ le_rfl) (by norm_num)
    · exact pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₄ (by norm_num)

private lemma discriminant_dvd_q9 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine power_q_div_discriminant q (k₂ := 2) (k₄ := 3) (h_coord_height := 5) (h_chain_inequality := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (pow_dvd_mul_of_dvd_add_le q h₁ h₃ (by norm_num))
  · exact dvd_add (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_dvd_add_le q (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₁ le_rfl) h₆ (by norm_num)
    · exact (pow_dvd_mul_of_dvd_add_le q h₂ h₆ (by norm_num)).mul_left 4
    · exact pow_dvd_mul_of_dvd_add_le q (pow_dvd_mul_of_dvd_add_le q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact pow_dvd_mul_of_dvd_add_le q h₂ (pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₃ le_rfl) (by norm_num)
    · exact pow_dvd_pow_of_dvd_weierstrass_curve_modular_arithmetic_2 q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma p_divides_a3_a4_a6_b2.p_divides_b4_b6_under_condition {W : WeierstrassCurve ℤ_[p]} (h : p_divides_a3_a4_a6_b2 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma divisibility_conditions.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_level_rel : ℕ}
    (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : h_level_rel ≤ i₆) : divisibility_conditions W j₁ j₂ j₃ j₄ h_level_rel :=
  ⟨pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h.1 h₁, pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h.2.1 h₂, pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h.2.2.1 h₃,
    pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h.2.2.2.1 h₄, pow_dvd_of_dvd_le_weierstrass_curve_modular_arithmetic_2 _ h.2.2.2.2 h₆⟩

private lemma divisibility_conditions.discriminant_divisible_by_p6 {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact discriminant_dvd_q6_minimal _ h₁ h₂ h₃ h₄ h₆

private lemma divisibility_conditions.discriminant_divisible_by_p9 {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact discriminant_dvd_q9 _ h₁ h₂ h₃ h₄ h₆

private lemma valuation_le_divisibility_exponent {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem valuation_bound_implication_result : valuation_bound_implication_weierstrass_curve_modular_arithmetic := by
  intro h_nonzero_points_sum p _ W κ hΔ hκ
  have boolean_component_weight {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := valuation_le_divisibility_exponent hΔ h
  cases κ with
  | kodaira_type_n n => exact max_le ((boolean_component_weight hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | ctor_kodaira_type => exact Nat.le_add_left 1 _
  | kodaira_type_2 =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.p_divides_b4_b6_under_condition
    refine Nat.succ_le_succ (boolean_component_weight (power_q_div_discriminant _ (k₂ := 1) (k₄ := 1) (h_coord_height := 1) (h_chain_inequality := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | ctor_variant =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.p_divides_b4_b6_under_condition
    refine Nat.succ_le_succ (boolean_component_weight (power_q_div_discriminant _ (k₂ := 1) (k₄ := 1) (h_coord_height := 1) (h_chain_inequality := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | kodaira_type_n_2 n =>
    cases n with
    | zero =>
      have := boolean_component_weight hκ.1.discriminant_divisible_by_p6
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := boolean_component_weight (h_nonzero_points_sum p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | kodaira_type_ctor =>
    have h : divisibility_conditions W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := boolean_component_weight h.discriminant_divisible_by_p6
    change 7 ≤ W.Δ.valuation + 1
    omega
  | kodaira_type_intro =>
    have := boolean_component_weight hκ.1.discriminant_divisible_by_p9
    change 8 ≤ W.Δ.valuation + 1
    omega
  | kodaira_type_variant =>
    have h : divisibility_conditions W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := boolean_component_weight h.discriminant_divisible_by_p9
    change 9 ≤ W.Δ.valuation + 1
    omega

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
