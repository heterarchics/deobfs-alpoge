module
public import Proofs.cubic_height_threshold_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real WeierstrassCurve

private theorem log_height_bound_positive (A B : ℤ) : 0 < log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem affine_weierstrass_equation {A B : ℤ} {x y : ℚ}
    (h : (weierstrass_curve_from_int A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [weierstrass_curve_from_int] using h1

private theorem smul_ne_zero_of_not_fin_add_order {A B : ℤ} {P : elliptic_curve_points_type A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem nonzero_point_nonzero_x_coordinate {A B : ℤ} {Q : elliptic_curve_points_type A B} (hQ : Q ≠ 0) : extract_denominator_from_elliptic_curve_point Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem log_x_coordinate_le_naive_height {A B : ℤ} (Q : elliptic_curve_points_type A B) :
    Real.log (extract_denominator_from_elliptic_curve_point Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [extract_denominator_from_elliptic_curve_point, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [extract_denominator_from_elliptic_curve_point, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem canonical_height_quadratic_under_scalar_mult (hQ : height_quadratic_homogeneity) {A B : ℤ} (hd : elliptic_curve_discriminant A B ≠ 0)
    (P : elliptic_curve_points_type A B) (k : ℕ) : canonical_height_valuation_height_bounds_5_3 (k • P) = (k : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem naive_height_log_bound {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (radical_diophantine_approximation_height_bounds x.den) + C₂ * log_height_bound_valuation_height_bounds_5_3 A B)
    {A B : ℤ} (hd : elliptic_curve_discriminant A B ≠ 0) {Q : elliptic_curve_points_type A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (radical_diophantine_approximation_height_bounds (extract_denominator_from_elliptic_curve_point Q)) + C₂ * log_height_bound_valuation_height_bounds_5_3 A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, weierstrass_curve_from_int]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (affine_weierstrass_equation h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [extract_denominator_from_elliptic_curve_point, Matrix.cons_val_zero]
    linarith

private theorem log_divisibility_bound {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : radical_diophantine_approximation_height_bounds D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (radical_diophantine_approximation_height_bounds D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have H_product_rule : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero H_product_rule) h
  have delta_bound_hypothesis : 0 < radical_diophantine_approximation_height_bounds D := by
    unfold radical_diophantine_approximation_height_bounds
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have not_lt_hyp : (0 : ℝ) < radical_diophantine_approximation_height_bounds D := by exact_mod_cast delta_bound_hypothesis
  calc 2 * Real.log (radical_diophantine_approximation_height_bounds D) = Real.log ((radical_diophantine_approximation_height_bounds D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos not_lt_hyp 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem log_base2_le_linear {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem quadratic_bound_from_height_constraints {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (left_kernel_of_one_minus_eps : 0 < J)
    (hx : 1 ≤ x) (h_extra_13 : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (transition_matrix_existence : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc left_kernel_of_one_minus_eps).le.trans h_extra_13
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have c1_j_le_abs : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) left_kernel_of_one_minus_eps.le
  have c2_mul_j_le_abs : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) left_kernel_of_one_minus_eps.le
  have neg_bound_2 : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) left_kernel_of_one_minus_eps.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left c1_j_le_abs transition_matrix_existence).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) left_kernel_of_one_minus_eps.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left h_extra_13 hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 left_kernel_of_one_minus_eps
  have reduction_coordinate_height_dichotomy : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have z_sub_x_ne_zero : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem quadratic_bound_linearization {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem discriminant_expression_simplification (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(base_exponent_eight : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [base_exponent_eight, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem opaque_theorem_16 : prop_height_bound_combined_E_D := by
  intro D E hH hC₁ hC₂ h_intro_last_2 global_height h_intro_var_30
  obtain ⟨hc, h_second_3⟩ := h_intro_var_30
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have log_height_division_bound := h_intro_last_2 A B hd P hP n hn2 kernel_nonzero
  have left_kernel_of_one_minus_eps := log_height_bound_positive A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact smul_ne_zero_of_not_fin_add_order hP (by omega)
  have hL := naive_height_log_bound hC₂ hd h2n
  have term_chkzle : (n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P - (base_exponent_eight : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [canonical_height_quadratic_under_scalar_mult hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, extract_denominator_from_elliptic_curve_point ((n / l) • P) ≠ 0 := fun l hl =>
    nonzero_point_nonzero_x_coordinate (smul_ne_zero_of_not_fin_add_order hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have extension_defect := log_divisibility_bound hnz log_height_division_bound
  have threshold_bound_indexing_construction : ∑ l ∈ n.primeFactors, Real.log (extract_denominator_from_elliptic_curve_point ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P * (1 / (l : ℝ) ^ 2) +
        (base_exponent_eight : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have bound_monotone_exponent := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [canonical_height_quadratic_under_scalar_mult hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at bound_monotone_exponent
    have nonvanishing_log_representation := log_x_coordinate_le_naive_height ((n / l) • P)
    have h_last_bound : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * canonical_height_valuation_height_bounds_5_3 P =
        (n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at threshold_bound_indexing_construction
  obtain ⟨hS, hcard⟩ := global_height n (by omega)
  have h_card_le_n : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (log_base2_le_linear (by omega))
  have hbound := quadratic_bound_from_height_constraints hc left_kernel_of_one_minus_eps hx1 (h_second_3 A B hd hr P hP) hS h_card_le_n
    (Nat.cast_nonneg _) hL term_chkzle (extension_defect.trans threshold_bound_indexing_construction)
  have hle := quadratic_bound_linearization hx1 hbound
  rw [discriminant_expression_simplification] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end valuation_height_bounds_4
