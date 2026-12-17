module

public import Proofs.torsion_valuation_height

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def x_plus_b2 (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def ell_z_ratio (R : W.toAffine.Point) : L :=
  R.xRep 1 / x_plus_b2 W R

private def ell_poly_s (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def ell_poly_t (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def ell_poly_discriminant (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma ell_addition_relations (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (x_plus_b2 W (P + Q) * x_plus_b2 W (P - Q)) =
      ell_poly_s W (x_plus_b2 W P * x_plus_b2 W Q)
        (x_plus_b2 W P * Q.xRep 1 + P.xRep 1 * x_plus_b2 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (x_plus_b2 W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * x_plus_b2 W (P - Q)) =
      ell_poly_t W (x_plus_b2 W P * x_plus_b2 W Q)
        (x_plus_b2 W P * Q.xRep 1 + P.xRep 1 * x_plus_b2 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      ell_poly_discriminant (x_plus_b2 W P * x_plus_b2 W Q)
        (x_plus_b2 W P * Q.xRep 1 + P.xRep 1 * x_plus_b2 W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [x_plus_b2, ell_poly_s, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [x_plus_b2, ell_poly_t, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [x_plus_b2, ell_poly_discriminant]
    linear_combination 144 * h2

end Algebra

section reduction_set_properties_matrix_quadratic_forms_2

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma nonarch_triangle_ineq (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma nonarch_sub_ineq (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact nonarch_triangle_ineq hf ha (by rwa [map_neg_eq_map])

private lemma nonarch_nat_le_one (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact nonarch_triangle_ineq hf ih (by simp)

private lemma nonarch_ofnat_le_one (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact nonarch_nat_le_one hf n

private lemma ell_addition_error_bound [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (reduction_coordinate_height_dichotomy : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : x_plus_b2 W R ≠ 0) (hQ : x_plus_b2 W Q ≠ 0)
    (r_expression : f (ell_z_ratio W R) ≤ e) (hQe : f (ell_z_ratio W Q) ≤ e) :
    x_plus_b2 W (R + Q) ≠ 0 ∧ x_plus_b2 W (R - Q) ≠ 0 ∧
      f (ell_z_ratio W (R + Q) + ell_z_ratio W (R - Q) -
        2 * (ell_z_ratio W R + ell_z_ratio W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := ell_addition_relations W R Q
  have h_config_exists : R.xRep 1 = ell_z_ratio W R * x_plus_b2 W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = ell_z_ratio W Q * x_plus_b2 W Q := (div_mul_cancel₀ _ hQ).symm
  rw [h_config_exists, hQx] at h0 h1
  set a := x_plus_b2 W R
  set b := x_plus_b2 W Q
  set choice_extension := ell_z_ratio W R
  set surj_valuation_struct := ell_z_ratio W Q
  set S := choice_extension + surj_valuation_struct with hS
  set T := choice_extension * surj_valuation_struct with hT
  set g_at_base := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (x_plus_b2 W (R + Q) * x_plus_b2 W (R - Q)) = (a * b) ^ 2 * g_at_base := by
    rw [h0]; simp only [ell_poly_s, hg0, hS, hT]; ring
  have e1 : μ * (x_plus_b2 W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * x_plus_b2 W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [ell_poly_t, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans r_expression
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have element_of_S_j : f S ≤ e := nonarch_triangle_ineq hf r_expression hQe
  have param_power : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul r_expression hQe (AbsoluteValue.nonneg _ _) he0
  have pair_four_eq_and := AbsoluteValue.nonneg f W.c₄
  have G_property_6 := AbsoluteValue.nonneg f W.c₆
  have abs_val_nneg := AbsoluteValue.nonneg f S
  have valuation_subring_integral_3 := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have h_f_bound_2 : f (g_at_base - 1) ≤ ρ ^ 2 * e := by
    have : g_at_base - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact nonarch_triangle_ineq hf (nonarch_triangle_ineq hf t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
  have h_one_le_base : 1 ≤ f g_at_base := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (g_at_base - (g_at_base - 1)) ≤ max (f g_at_base) (ρ ^ 2 * e) :=
      nonarch_sub_ineq hf (le_max_left _ _) (h_f_bound_2.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have adjoin_algebraic : g_at_base ≠ 0 := by
    intro h
    rw [h, map_zero] at h_one_le_base
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have H_product_rule : x_plus_b2 W (R + Q) * x_plus_b2 W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab adjoin_algebraic e0.symm
  have sum_abs_nonneg := left_ne_zero_of_mul H_product_rule
  have h_log_bound_23 := right_ne_zero_of_mul H_product_rule
  refine ⟨sum_abs_nonneg, h_log_bound_23, ?_⟩
  have v_le_bound_expr : (ell_z_ratio W (R + Q) + ell_z_ratio W (R - Q)) * g_at_base = g1 := by
    have h' : (ell_z_ratio W (R + Q) + ell_z_ratio W (R - Q)) * ((a * b) ^ 2 * g_at_base) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [ell_z_ratio]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((ell_z_ratio W (R + Q) + ell_z_ratio W (R - Q)) * g_at_base) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : ell_z_ratio W (R + Q) + ell_z_ratio W (R - Q) - 2 * (choice_extension + surj_valuation_struct) =
      (g1 - 2 * S * g_at_base) / g_at_base := by
    rw [eq_div_iff adjoin_algebraic, sub_mul, v_le_bound_expr]
  have hnum : g1 - 2 * S * g_at_base = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have primrec_snd_unpair : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have witt_vector_generator_root_height_bounds_3_2 : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarch_ofnat_le_one hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have h_f_bound : f (g1 - 2 * S * g_at_base) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine nonarch_sub_ineq hf (nonarch_sub_ineq hf (nonarch_sub_ineq hf ?_ primrec_snd_unpair) witt_vector_generator_root_height_bounds_3_2) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * g_at_base) / f g_at_base ≤ f (g1 - 2 * S * g_at_base) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact h_f_bound

end reduction_set_properties_matrix_quadratic_forms_2

section h_section_10

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma ell_scalar_mult_error_bound (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (reduction_coordinate_height_dichotomy : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : x_plus_b2 W P ≠ 0) (hPs : ρ ^ 2 * f (ell_z_ratio W P) < 1) (n : ℕ) :
    x_plus_b2 W (n • P) ≠ 0 ∧
      f (ell_z_ratio W (n • P) - (n : L) ^ 2 * ell_z_ratio W P) ≤
        ρ ^ 4 * f (ell_z_ratio W P) ^ 3 := by
  set e := f (ell_z_ratio W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (ell_z_ratio W R - (k : L) ^ 2 * ell_z_ratio W P) ≤ ρ ^ 4 * e ^ 3 →
        f (ell_z_ratio W R) ≤ e := by
    intro R k hR
    have hsplit : ell_z_ratio W R = (ell_z_ratio W R - (k : L) ^ 2 * ell_z_ratio W P) +
        (k : L) ^ 2 * ell_z_ratio W P := by ring
    rw [hsplit]
    refine nonarch_triangle_ineq hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (nonarch_nat_le_one hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (x_plus_b2 W (k • P) ≠ 0 ∧
      f (ell_z_ratio W (k • P) - (k : L) ^ 2 * ell_z_ratio W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (x_plus_b2 W ((k + 1) • P) ≠ 0 ∧
      f (ell_z_ratio W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * ell_z_ratio W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [x_plus_b2]
      · have h0 : ell_z_ratio W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * ell_z_ratio W P = 0 := by
          simp [ell_z_ratio]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : ell_z_ratio W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * ell_z_ratio W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨h_intro_39, from_membership⟩⟩ := ih
      refine ⟨⟨h_intro_39, from_membership⟩, ?_⟩
      obtain ⟨sum_abs_nonneg, -, hE⟩ :=
        ell_addition_error_bound hf hρ h4 reduction_coordinate_height_dichotomy hPs (R := (k + 1) • P) (Q := P) h_intro_39 hP
        (small _ _ from_membership) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at sum_abs_nonneg
      refine ⟨sum_abs_nonneg, ?_⟩
      have hsplit :
          ell_z_ratio W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * ell_z_ratio W P =
          (ell_z_ratio W ((k + 1 + 1) • P) + ell_z_ratio W (k • P) -
            2 * (ell_z_ratio W ((k + 1) • P) + ell_z_ratio W P)) -
          (ell_z_ratio W (k • P) - (k : L) ^ 2 * ell_z_ratio W P) +
          2 * (ell_z_ratio W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * ell_z_ratio W P) := by
        push_cast
        ring
      rw [hsplit]
      refine nonarch_triangle_ineq hf (nonarch_sub_ineq hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (ell_z_ratio W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * ell_z_ratio W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact nonarch_ofnat_le_one hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end h_section_10

section theory_with_continuous_lub

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def adic_absolute_value : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma adic_absolute_value_is_nonarchimedean : IsNonarchimedean (adic_absolute_value w) :=
  w.isNonarchimedean_adicAbv _

private lemma adic_valuation_order_equiv (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ adic_absolute_value w a ≤ adic_absolute_value w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma adic_valuation_one_implies_adic_one {a : L} (ha : w.valuation L a = 1) : adic_absolute_value w a = 1 := by
  apply le_antisymm
  · rw [← map_one (adic_absolute_value w), ← adic_valuation_order_equiv, ha, map_one]
  · rw [← map_one (adic_absolute_value w), ← adic_valuation_order_equiv, ha, map_one]

end theory_with_continuous_lub

theorem main_result_torsion_point_valuation_bound : torsion_point_valuation_bound_valuation_height_bounds_5 := by
  intro L _ _ W w p x y h hΔ hp h_not_in_ideal_2 h4 hpP
  classical
  set f := adic_absolute_value w with hf_def
  have hf : IsNonarchimedean f := adic_absolute_value_is_nonarchimedean w
  have key := adic_valuation_order_equiv w
  have val_eq_one_3 : f (2 * 3 * p) = 1 := by
    have := adic_valuation_one_implies_adic_one w h_not_in_ideal_2
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at val_eq_one_3
  have h_pow_ne_zero := nonarch_ofnat_le_one hf (f := f) 2
  have h_mem_integer_ne := nonarch_ofnat_le_one hf (f := f) 3
  have intertwining_structured_decomposition_partition_3 := nonarch_nat_le_one hf (f := f) p
  have h_pow_le_pow_7 := AbsoluteValue.nonneg f (2 : L)
  have t_pow_bound := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul h_mem_integer_ne intertwining_structured_decomposition_partition_3 hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul h_pow_ne_zero intertwining_structured_decomposition_partition_3 hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul h_pow_ne_zero h_mem_integer_ne t_pow_bound zero_le_one]
  have h_delta_abs_pos : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with h_rho_def
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_delta_abs_pos _
  have h_lt_half_im : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow h_delta_abs_pos.le (by norm_num)
  have h_c_sq_bound : f W.c₄ ≤ ρ ^ 4 := by
    have h_a4_ne_zero := (key _ _).1 h4
    rw [map_pow, ← h_lt_half_im] at h_a4_ne_zero
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact h_a4_ne_zero)
  have h_c6_eq : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine nonarch_sub_ineq hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, h_lt_half_im]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact nonarch_ofnat_le_one hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have gauss_theta_witness : x_plus_b2 W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [x_plus_b2]
    have h_log_height_nonneg_2 : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : ell_z_ratio W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [ell_z_ratio, gauss_theta_witness]
    have hPs : ρ ^ 2 * f (ell_z_ratio W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ h_log_height_nonneg_2)]
      exact hlt
    obtain ⟨-, hbound⟩ := ell_scalar_mult_error_bound hf hρ h_c_sq_bound h_c6_eq (gauss_theta_witness ▸ h_log_height_nonneg_2) hPs p
    rw [hpP, hinv] at hbound
    have house_zero_eq_zero_house_function_and_theta_polynomials : ell_z_ratio W (0 : W.toAffine.Point) = 0 := by simp [ell_z_ratio]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero h_log_height_nonneg_2)
    have h_j_bound_2 : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) h_j_bound_2 (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have h_log_height_nonneg_2 := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← h_lt_half_im]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have h_log_432 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have h_bound_plus_kappa : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, h_log_432, one_mul, map_pow] at this
      rw [this]
      refine nonarch_sub_ineq hf (nonarch_sub_ineq hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← h_lt_half_im]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end valuation_height_bounds_4
