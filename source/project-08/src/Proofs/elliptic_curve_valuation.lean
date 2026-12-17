module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace elliptic_torsion_valuation

section normal_basis_duality

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma valuation_mul_lt_of_pos {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a < b) :
    c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 hc)

private lemma valuation_mul_eq_one_imp_eq_one_elliptic_torsion_valuation {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this
  exact lt_irrefl _ this

private lemma valuation_nat_le_one_elliptic_torsion_valuation (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  exact_mod_cast this

lemma valuation_six_p_eq_one_decompose (p : ℕ) (reduction_coordinate_height_dichotomy : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have h2 := valuation_nat_le_one_elliptic_torsion_valuation w 2
  have h3 := valuation_nat_le_one_elliptic_torsion_valuation w 3
  have hp := valuation_nat_le_one_elliptic_torsion_valuation w p
  push_cast at h2 h3
  have e : (6 * p : L) = 2 * (3 * p) := by ring
  rw [e, map_mul, map_mul] at reduction_coordinate_height_dichotomy
  have h_positivity_bound : w.valuation L 3 * w.valuation L (p : L) ≤ 1 := mul_le_one' h3 hp
  have a2 := valuation_mul_eq_one_imp_eq_one_elliptic_torsion_valuation h2 h_positivity_bound reduction_coordinate_height_dichotomy
  rw [a2, one_mul] at reduction_coordinate_height_dichotomy
  exact ⟨a2, valuation_mul_eq_one_imp_eq_one_elliptic_torsion_valuation h3 hp reduction_coordinate_height_dichotomy, by rw [mul_comm] at reduction_coordinate_height_dichotomy; exact valuation_mul_eq_one_imp_eq_one_elliptic_torsion_valuation hp h3 reduction_coordinate_height_dichotomy⟩

end normal_basis_duality

section Points

variable {L : Type} [Field L]

noncomputable def x_plus_b2 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x _ _ => 12 * x + E.b₂

noncomputable def y_plus_a1x_a3 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

lemma x_plus_b2_neg_p (E : WeierstrassCurve L) (P : E.toAffine.Point) :
    x_plus_b2 E (-P) = x_plus_b2 E P ∧ y_plus_a1x_a3 E (-P) = -y_plus_a1x_a3 E P := by
  cases P with
  | zero => exact ⟨rfl, by simp [y_plus_a1x_a3]; rfl⟩
  | some x y h =>
    refine ⟨rfl, ?_⟩
    show 2 * E.toAffine.negY x y + E.a₁ * x + E.a₃ = -(2 * y + E.a₁ * x + E.a₃)
    simp only [Affine.negY]
    ring

private lemma cubic_relation_432y2 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    432 * y_plus_a1x_a3 E P ^ 2 = x_plus_b2 E P ^ 3 - 3 * E.c₄ * x_plus_b2 E P - 2 * E.c₆ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [x_plus_b2, y_plus_a1x_a3, c₄, c₆, b₂, b₄, b₆]
    linear_combination 1728 * he

lemma x_plus_b2_finite_point (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    x_plus_b2 E P = 12 * P.xRep 0 + E.b₂ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => simp [x_plus_b2, Affine.Point.xRep_some]

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (E : WeierstrassCurve L) (p : ℕ)

structure torsion_valuation_hypotheses : Prop where
  hΔ : E.Δ ≠ 0
  hp : p.Prime
  p_ge_five : 5 ≤ p
  reduction_coordinate_height_dichotomy : w.valuation L (6 * p : L) = 1
  hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ

variable {w E p}

lemma valuation_bound_torsion (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (hG : torsion_valuation_hypotheses w E p)
    (P : E.toAffine.Point) (hP : p • P = 0) :
    w.valuation L (x_plus_b2 E P) ^ 6 ≤ w.valuation L E.Δ ∧
      w.valuation L (y_plus_a1x_a3 E P) ^ 4 ≤ w.valuation L E.Δ := by
  cases P with
  | zero => simp [x_plus_b2, y_plus_a1x_a3]
  | some x y h =>
    obtain ⟨h1, h2⟩ := hI L E w p x y h hG.hΔ hG.hp hG.reduction_coordinate_height_dichotomy hG.hc hP
    rw [map_pow] at h1 h2
    exact ⟨h1, h2⟩

lemma torsion_injectivity_valuation (left_kernel_of_one_minus_eps : torsion_point_injectivity) (hG : torsion_valuation_hypotheses w E p)
    (P Q : E.toAffine.Point) (hP : p • P = 0) (hQ : p • Q = 0) (hP0 : P ≠ 0) (h_log_height_nonneg : Q ≠ 0)
    (hX : w.valuation L (x_plus_b2 E P - x_plus_b2 E Q) ^ 6 < w.valuation L E.Δ)
    (hY : w.valuation L (y_plus_a1x_a3 E P - y_plus_a1x_a3 E Q) ^ 4 < w.valuation L E.Δ) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl h_log_height_nonneg
    | some x₂ y₂ h₂ =>
      have ex : 12 * (x₁ - x₂) = x_plus_b2 E (.some x₁ y₁ h₁) - x_plus_b2 E (.some x₂ y₂ h₂) := by
        simp only [x_plus_b2]; ring
      have eval_mv_poly_map : 2 * (y₁ - y₂) + E.a₁ * (x₁ - x₂) =
          y_plus_a1x_a3 E (.some x₁ y₁ h₁) - y_plus_a1x_a3 E (.some x₂ y₂ h₂) := by
        simp only [y_plus_a1x_a3]; ring
      obtain ⟨rfl, rfl⟩ := left_kernel_of_one_minus_eps L E w p x₁ y₁ x₂ y₂ h₁ h₂ hG.hΔ hG.hp hG.reduction_coordinate_height_dichotomy hG.hc hP hQ
        (by rw [ex, map_pow]; exact hX) (by rw [eval_mv_poly_map, map_pow]; exact hY)
      rfl

private lemma torsion_point_ne_neg_self (hG : torsion_valuation_hypotheses w E p) (P : E.toAffine.Point) (hP : p • P = 0)
    (hP0 : P ≠ 0) : P ≠ -P := by
  intro h
  have h2 : (2 : ℕ) • P = 0 := by rw [two_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel P
  have hodd : Odd p := hG.hp.odd_of_ne_two (by have := hG.p_ge_five; omega)
  obtain ⟨k, hk⟩ := hodd
  have : p • P = P := by rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  exact hP0 (this.symm.trans hP)

lemma valuation_y_exact_eq_delta (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    (hG : torsion_valuation_hypotheses w E p) (P : E.toAffine.Point) (hP : p • P = 0) (hP0 : P ≠ 0) :
    w.valuation L (y_plus_a1x_a3 E P) ^ 4 = w.valuation L E.Δ := by
  refine le_antisymm (valuation_bound_torsion hI hG P hP).2 (not_lt.1 fun hlt => ?_)
  have h_ne_zero_right : w.valuation L E.Δ ≠ 0 := by simpa using hG.hΔ
  refine torsion_point_ne_neg_self hG P hP hP0 (torsion_injectivity_valuation left_kernel_of_one_minus_eps hG P (-P) hP (by rw [smul_neg, hP, neg_zero])
    hP0 (neg_ne_zero.2 hP0) ?_ ?_)
  · rw [(x_plus_b2_neg_p E P).1, sub_self, map_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 h_ne_zero_right
  · rw [(x_plus_b2_neg_p E P).2, sub_neg_eq_add, ← two_mul, map_mul,
      (valuation_six_p_eq_one_decompose w p hG.reduction_coordinate_height_dichotomy).1, one_mul]
    exact hlt

end Points

section Action

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

noncomputable def galois_action_on_affine_points (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (σ : L →ₐ[F] L)

omit [NumberField L] in
lemma galois_fixes_curve_coefficients (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    σ (W.baseChange L).b₂ = (W.baseChange L).b₂ ∧ σ (W.baseChange L).a₁ = (W.baseChange L).a₁ ∧
    σ (W.baseChange L).a₃ = (W.baseChange L).a₃ ∧ σ (W.baseChange L).c₄ = (W.baseChange L).c₄ ∧
    σ (W.baseChange L).c₆ = (W.baseChange L).c₆ ∧ σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
  simp only [WeierstrassCurve.baseChange, map_b₂, map_a₁, map_a₃, map_c₄, map_c₆, map_Δ,
    AlgEquiv.commutes, and_self]

lemma galois_commutes_with_x_and_z_coordinates (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    x_plus_b2 _ (galois_action_on_affine_points W σ P) = σ (x_plus_b2 _ P) ∧
      y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P) = σ (y_plus_a1x_a3 _ P) := by
  obtain ⟨hb, imaginary_part_inequality, analytic_equiv_property_implication, -⟩ := galois_fixes_curve_coefficients W σ
  cases P with
  | zero => exact ⟨by simp [galois_action_on_affine_points, x_plus_b2]; rfl, by simp [galois_action_on_affine_points, y_plus_a1x_a3]; rfl⟩
  | some x y h =>
    refine ⟨?_, ?_⟩
    · show 12 * σ x + (W.baseChange L).b₂ = σ (12 * x + (W.baseChange L).b₂)
      rw [map_add, map_mul, hb, map_ofNat]
    · show 2 * σ y + (W.baseChange L).a₁ * σ x + (W.baseChange L).a₃ =
        σ (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃)
      rw [map_add, map_add, map_mul, map_mul, imaginary_part_inequality, analytic_equiv_property_implication, map_ofNat]

omit [NumberField L] in
lemma galois_preserves_nonzero_points (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) : galois_action_on_affine_points W σ P ≠ 0 := by
  intro h
  apply hP
  apply Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [map_zero]
  exact h

private lemma galois_preserves_unit_valuation {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ) {z : L}
    (hz : w.valuation L z = 1) : w.valuation L (σ z) = 1 := by
  have e : σ z = z + (σ z - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hσ z hz.le)]
  exact hz

lemma galois_preserves_discriminant_valuation_power (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ)
    (hΔ : (W.baseChange L).Δ ≠ 0) {a : L} {k : ℕ}
    (ha : w.valuation L a ^ k = w.valuation L (W.baseChange L).Δ) :
    w.valuation L (σ a) ^ k = w.valuation L (W.baseChange L).Δ := by
  have h_ne_zero_right : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hΔ
  have h1 : w.valuation L (a ^ k / (W.baseChange L).Δ) = 1 := by
    rw [map_div₀, map_pow, ha, div_self h_ne_zero_right]
  have h2 := galois_preserves_unit_valuation hσ h1
  rw [map_div₀, map_pow, (galois_fixes_curve_coefficients W σ).2.2.2.2.2] at h2
  rw [map_div₀, map_pow] at h2
  rwa [div_eq_one_iff_eq h_ne_zero_right] at h2

private lemma galois_reduces_valuation_of_difference {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ) {a b : L} (hb : b ≠ 0)
    (hab : w.valuation L a ≤ w.valuation L b) (hvb : w.valuation L (σ b) = w.valuation L b) :
    w.valuation L (σ a - σ b / b * a) < w.valuation L b := by
  have valuation_ne_zero : w.valuation L b ≠ 0 := by simpa using hb
  have decomp_partition : σ b ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact valuation_ne_zero hvb.symm
  have hz : w.valuation L (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hab zero_le
  have opaque_X_property_from_group_data := hσ (a / b) hz
  rw [map_div₀] at opaque_X_property_from_group_data
  have e : σ a - σ b / b * a = σ b * (σ a / σ b - a / b) := by field_simp
  rw [e, map_mul, hvb]
  simpa using valuation_mul_lt_of_pos valuation_ne_zero opaque_X_property_from_group_data

end Action


section h_section_24

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma valuation_sum_strict_bound_elliptic_torsion_valuation {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a + b) ^ n < D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n) ha

private lemma valuation_sum_nonstrict_bound_elliptic_torsion_valuation {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a + b) ^ n ≤ D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n).trans hb
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n).trans ha

private lemma valuation_diff_strict_bound {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a - b) ^ n < D := by
  rw [sub_eq_add_neg]
  exact valuation_sum_strict_bound_elliptic_torsion_valuation ha (by rwa [Valuation.map_neg])

private lemma valuation_diff_nonstrict_bound {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a - b) ^ n ≤ D := by
  rw [sub_eq_add_neg]
  exact valuation_sum_nonstrict_bound_elliptic_torsion_valuation ha (by rwa [Valuation.map_neg])

private lemma valuation_power_mul_exponent (x : WithZero (Multiplicative ℤ)) (m n : ℕ) :
    (x ^ m) ^ n = x ^ (m * n) := (pow_mul x m n).symm

end h_section_24

lemma torsion_point_valuation_condition (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {E : WeierstrassCurve L}
    {p : ℕ} (hG : torsion_valuation_hypotheses w E p) (T : E.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ w.valuation L (x_plus_b2 E (k • T)) ^ 6 = w.valuation L E.Δ := by
  set D := w.valuation L E.Δ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hG.hΔ
  have p_ge_five := hG.p_ge_five
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have valuation_subring_integral_2 : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    omega
  have h_ramsey_bound : p • (2 • T) = 0 := by rw [smul_comm, hpT, smul_zero]
  have two_smul_ne_zero : 2 • T ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  obtain ⟨h2, h3, -⟩ := valuation_six_p_eq_one_decompose w p hG.reduction_coordinate_height_dichotomy
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hX1 : w.valuation L (x_plus_b2 E T) ^ 6 < D := by
    have h1 := kernel_nonzero 1 (Or.inl rfl)
    rw [one_nsmul] at h1
    exact lt_of_le_of_ne (valuation_bound_torsion hI hG T hpT).1 h1
  have hX2 : w.valuation L (x_plus_b2 E (2 • T)) ^ 6 < D :=
    lt_of_le_of_ne (valuation_bound_torsion hI hG _ h_ramsey_bound).1 (kernel_nonzero 2 (Or.inr rfl))
  have h_c6_eq : w.valuation L E.c₄ ^ 6 ≤ D ^ 2 := by
    have hc := hG.hc
    rw [map_pow] at hc
    have := pow_le_pow_left₀ zero_le hc 2
    rwa [valuation_power_mul_exponent] at this
  have h_poly_ineq_2 : ∀ X : L, w.valuation L X ^ 6 < D → w.valuation L (X ^ 3) ^ 2 < D := by
    intro X hX
    rw [map_pow, valuation_power_mul_exponent]
    exact hX
  have log_height_bound : ∀ X : L, w.valuation L X ^ 6 < D →
      w.valuation L (3 * (E.c₄ * X)) ^ 2 < D := by
    intro X hX
    rw [map_mul, h3, one_mul, map_mul]
    refine lt_of_pow_lt_pow_left₀ 3 zero_le ?_
    calc ((w.valuation L E.c₄ * w.valuation L X) ^ 2) ^ 3
        = w.valuation L E.c₄ ^ 6 * w.valuation L X ^ 6 := by
          rw [valuation_power_mul_exponent, mul_pow]
      _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
      _ < D ^ 2 * D := mul_lt_mul_of_pos_left hX (pow_pos (zero_lt_iff.2 hD0) 2)
      _ = D ^ 3 := by rw [← pow_succ]
  have e : (432 : L) * ((y_plus_a1x_a3 E T - y_plus_a1x_a3 E (2 • T)) * (y_plus_a1x_a3 E T + y_plus_a1x_a3 E (2 • T))) =
      (x_plus_b2 E T ^ 3 + -(x_plus_b2 E (2 • T) ^ 3)) +
        (-(3 * (E.c₄ * x_plus_b2 E T)) + 3 * (E.c₄ * x_plus_b2 E (2 • T))) := by
    linear_combination cubic_relation_432y2 E T valuation_subring_integral_2 - cubic_relation_432y2 E (2 • T) two_smul_ne_zero
  have h_log_432 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3,
      one_pow, one_pow, mul_one]
  have hrhs : w.valuation L ((x_plus_b2 E T ^ 3 + -(x_plus_b2 E (2 • T) ^ 3)) +
      (-(3 * (E.c₄ * x_plus_b2 E T)) + 3 * (E.c₄ * x_plus_b2 E (2 • T)))) ^ 2 < D :=
    valuation_sum_strict_bound_elliptic_torsion_valuation (valuation_sum_strict_bound_elliptic_torsion_valuation (h_poly_ineq_2 _ hX1) (by rw [Valuation.map_neg]; exact h_poly_ineq_2 _ hX2))
      (valuation_sum_strict_bound_elliptic_torsion_valuation (by rw [Valuation.map_neg]; exact log_height_bound _ hX1) (log_height_bound _ hX2))
  rw [← e, map_mul, h_log_432, one_mul, map_mul, mul_pow] at hrhs
  have h_ball_bound_2 := valuation_bound_torsion hI hG T hpT
  have torsion_bound := valuation_bound_torsion hI hG _ h_ramsey_bound
  rcases lt_or_eq_of_le (valuation_diff_nonstrict_bound h_ball_bound_2.2 torsion_bound.2) with hA | hA
  · have h := torsion_injectivity_valuation left_kernel_of_one_minus_eps hG T (2 • T) hpT h_ramsey_bound valuation_subring_integral_2 two_smul_ne_zero (valuation_diff_strict_bound hX1 hX2) hA
    apply valuation_subring_integral_2
    calc T = 2 • T - T := by rw [two_nsmul, add_sub_cancel_right]
      _ = 0 := by rw [← h, sub_self]
  rcases lt_or_eq_of_le (valuation_sum_nonstrict_bound_elliptic_torsion_valuation h_ball_bound_2.2 torsion_bound.2) with hB | hB
  · have h := torsion_injectivity_valuation left_kernel_of_one_minus_eps hG T (-(2 • T)) hpT (by rw [smul_neg, h_ramsey_bound, neg_zero]) valuation_subring_integral_2
      (neg_ne_zero.2 two_smul_ne_zero) (by rw [(x_plus_b2_neg_p E _).1]; exact valuation_diff_strict_bound hX1 hX2)
      (by rw [(x_plus_b2_neg_p E _).2, sub_neg_eq_add]; exact hB)
    have h_bound_28 : (3 : ℕ) • T = 0 := by
      calc (3 : ℕ) • T = T + 2 • T := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
        _ = -(2 • T) + 2 • T := by rw [← h]
        _ = 0 := neg_add_cancel _
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h_bound_28
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq := pow_lt_pow_left₀ hrhs zero_le two_ne_zero
  rw [mul_pow, valuation_power_mul_exponent, valuation_power_mul_exponent, hA, hB, sq] at hsq
  exact lt_irrefl _ hsq


section Character

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

lemma galois_x_coordinate_valuation_inequality (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (hG : torsion_valuation_hypotheses w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (h_x_nonneg : w.valuation L (x_plus_b2 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ P) -
        x_plus_b2 _ (galois_action_on_affine_points W σ P₀) / x_plus_b2 _ P₀ * x_plus_b2 _ P) <
      w.valuation L (x_plus_b2 _ P₀) := by
  have h_ne_zero_right : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : x_plus_b2 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_x_nonneg; exact h_ne_zero_right h_x_nonneg.symm
  have hab : w.valuation L (x_plus_b2 _ P) ≤ w.valuation L (x_plus_b2 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_x_nonneg]; exact (valuation_bound_torsion hI hG P hP).1
  have hvb : w.valuation L (σ (x_plus_b2 _ P₀)) = w.valuation L (x_plus_b2 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1 ?_
    rw [h_x_nonneg]; exact galois_preserves_discriminant_valuation_power W hσ hG.hΔ h_x_nonneg
  rw [(galois_commutes_with_x_and_z_coordinates W σ P).1, (galois_commutes_with_x_and_z_coordinates W σ P₀).1]
  exact galois_reduces_valuation_of_difference hσ hb hab hvb

lemma galois_z_coordinate_valuation_inequality (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    (hG : torsion_valuation_hypotheses w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hP₀ : p • P₀ = 0) (h_p_ne_zero_2 : P₀ ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P) -
        y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀ * y_plus_a1x_a3 _ P) <
      w.valuation L (y_plus_a1x_a3 _ P₀) := by
  have h_trace_mem := valuation_y_exact_eq_delta hI left_kernel_of_one_minus_eps hG P₀ hP₀ h_p_ne_zero_2
  have h_ne_zero_right : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : y_plus_a1x_a3 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_trace_mem; exact h_ne_zero_right h_trace_mem.symm
  have hab : w.valuation L (y_plus_a1x_a3 _ P) ≤ w.valuation L (y_plus_a1x_a3 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le ?_
    rw [h_trace_mem]; exact (valuation_bound_torsion hI hG P hP).2
  have hvb : w.valuation L (σ (y_plus_a1x_a3 _ P₀)) = w.valuation L (y_plus_a1x_a3 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1 ?_
    rw [h_trace_mem]; exact galois_preserves_discriminant_valuation_power W hσ hG.hΔ h_trace_mem
  rw [(galois_commutes_with_x_and_z_coordinates W σ P).2, (galois_commutes_with_x_and_z_coordinates W σ P₀).2]
  exact galois_reduces_valuation_of_difference hσ hb hab hvb

end Character

end elliptic_torsion_valuation

end valuation_height_bounds_4
