module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

section section_ctx_3

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma product_eq_one_implies_eq_one_valuation_height_bounds_5 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_integer_le_one_valuation_height_bounds_5 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma valuation_nat_le_one_valuation_height_bounds_5_4 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using valuation_integer_le_one_valuation_height_bounds_5 w n

private def close_mod_one_relation (a b : L) : Prop :=
  w.valuation L a ≤ 1 ∧ w.valuation L b ≤ 1 ∧ w.valuation L (a - b) < 1

private lemma close_mod_one_refl {a : L} (ha : w.valuation L a ≤ 1) : close_mod_one_relation w a a :=
  ⟨ha, ha, by simp⟩

private lemma close_mod_one_integer (n : ℤ) : close_mod_one_relation w (n : L) (n : L) :=
  close_mod_one_refl w (valuation_integer_le_one_valuation_height_bounds_5 w n)

private lemma close_mod_one_nat_at_least_two (n : ℕ) [n.AtLeastTwo] : close_mod_one_relation w (OfNat.ofNat n : L) (OfNat.ofNat n) :=
  close_mod_one_refl w (valuation_nat_le_one_valuation_height_bounds_5_4 w n)

private lemma close_mod_one_relation.add {a b c d : L} (h : close_mod_one_relation w a b) (h' : close_mod_one_relation w c d) :
    close_mod_one_relation w (a + c) (b + d) := by
  refine ⟨(w.valuation L).map_add_le h.1 h'.1, (w.valuation L).map_add_le h.2.1 h'.2.1, ?_⟩
  rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
  exact (w.valuation L).map_add_lt h.2.2 h'.2.2

private lemma close_mod_one_relation.tag_negate {a b : L} (h : close_mod_one_relation w a b) : close_mod_one_relation w (-a) (-b) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
  rw [show -a - -b = -(a - b) by ring, Valuation.map_neg]
  exact h.2.2

private lemma close_mod_one_relation.sub_2 {a b c d : L} (h : close_mod_one_relation w a b) (h' : close_mod_one_relation w c d) :
    close_mod_one_relation w (a - c) (b - d) := by
  simpa [sub_eq_add_neg] using h.add w h'.tag_negate

private lemma close_mod_one_relation.mul {a b c d : L} (h : close_mod_one_relation w a b) (h' : close_mod_one_relation w c d) :
    close_mod_one_relation w (a * c) (b * d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' h.1 h'.1
  · rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1
  rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
  refine (w.valuation L).map_add_lt ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.1) h'.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h'.2.1) h.2.2

private lemma close_mod_one_relation.pow {a b : L} (h : close_mod_one_relation w a b) (n : ℕ) : close_mod_one_relation w (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using close_mod_one_integer w 1
  | succ n ih => simpa [pow_succ] using ih.mul w h

private lemma close_mod_one_relation.valuation_one_on_units {a b : L} (h : close_mod_one_relation w a b) (hb : w.valuation L b = 1) :
    w.valuation L a = 1 := by
  rw [show a = b + (a - b) by ring, (w.valuation L).map_add_eq_of_lt_left (hb ▸ h.2.2), hb]

private lemma close_mod_one_relation.log_level_div {a b c d : L} (h : close_mod_one_relation w a b) (h' : close_mod_one_relation w c d)
    (hd : w.valuation L d = 1) : close_mod_one_relation w (a / c) (b / d) := by
  have hc : w.valuation L c = 1 := h'.valuation_one_on_units w hd
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have moller_character_formula : d ≠ 0 := fun h0 => by simp [h0] at hd
  refine ⟨by rw [map_div₀, hc, div_one]; exact h.1, by rw [map_div₀, hd, div_one]; exact h.2.1, ?_⟩
  rw [show a / c - b / d = ((a - b) * d - b * (c - d)) / (c * d) by field_simp; ring,
    map_div₀, map_mul, hc, hd, mul_one, div_one]
  refine lt_of_le_of_lt ((w.valuation L).map_sub _ _) (max_lt ?_ ?_)
  · rw [map_mul, hd, mul_one]; exact h.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.2.1) h'.2.2

private lemma close_mod_one_relation.equiv_valuation_diff {a b c d : L} (h : close_mod_one_relation w a b) (h' : close_mod_one_relation w c d)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : w.valuation L (b - d) = 1) : w.valuation L (a - c) = 1 :=
  (h.sub_2 w h').valuation_one_on_units w homogeneous_poly_eval_bound_galois_valuation_analytic_structure

private lemma prod_valuation_lt_one_exists (m : Multiset L) (f : L → L)
    (hm : ∀ r ∈ m, w.valuation L (f r) ≤ 1) (h : w.valuation L (m.map f).prod < 1) :
    ∃ r ∈ m, w.valuation L (f r) < 1 := by
  by_contra hc
  push Not at hc
  have : w.valuation L (m.map f).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact le_antisymm (hm r hr) (hc r hr)
  exact (lt_irrefl _ (this ▸ h))


private def valuation_ideal_maximal : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L (a : L) < 1}
  add_mem' {a b} ha hb := by
    change w.valuation L ((a : L) + b) < 1
    exact (w.valuation L).map_add_lt ha hb
  zero_mem' := by change w.valuation L (0 : L) < 1; simp
  smul_mem' c a ha := by
    change w.valuation L ((c : L) * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).mp c.2)) ha

private lemma unit_leading_coeff_root_valuation (q : (w.valuation L).integer[X])
    (hq : IsUnit q.leadingCoeff) {x : L} (hx : (q.map (w.valuation L).integer.subtype).eval x = 0) :
    w.valuation L x ≤ 1 := by
  obtain ⟨u, hu⟩ := hq
  have h_nat_degree_bound : (C (↑u⁻¹ : (w.valuation L).integer) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  have hint : IsIntegral (w.valuation L).integer x := by
    refine ⟨_, h_nat_degree_bound, ?_⟩
    rw [eval₂_eq_eval_map, Polynomial.map_mul, eval_mul]
    have : (q.map (algebraMap (w.valuation L).integer L)).eval x = 0 := hx
    rw [this, mul_zero]
  exact (Valuation.integer.integers (w.valuation L)).mem_of_integral hint

end section_ctx_3

section heights_valuations_kahler

private lemma monomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_j0_t j₀ t).map φ = weierstrass_curve_j0_t j₀ (φ t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [map_ofNat]

private lemma polynomial_coefficients_vanish {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (weierstrass_curve_j0_t j₀ t).a₁ = 0 ∧ (weierstrass_curve_j0_t j₀ t).a₂ = 0 ∧ (weierstrass_curve_j0_t j₀ t).a₃ = 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> simp

private lemma curve_discriminant_nonzero_char_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (t : K)
    (ht : ∀ n : ℕ, 0 < n → t ^ n ≠ 1) : (weierstrass_curve_j0_t j₀ t).Δ ≠ 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } =
        1259712 * (1 - t ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 2 (by norm_num)).symm)
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } =
        -1259712 * (1 - t ^ 3) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 3 (by norm_num)).symm)

private lemma point_x_coordinate {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep = ![Q.xRep 0, 1] := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => simp [Affine.Point.xRep_some]

private lemma doubling_formula {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R : W.toAffine.Point) (hR : R ≠ 0)
    (mul_bound : R + R ≠ 0) :
    4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆) ≠ 0 ∧
      (R + R).xRep 0 = (R.xRep 0 ^ 4 - 2 * W.a₄ * R.xRep 0 ^ 2 - 8 * W.a₆ * R.xRep 0 + W.a₄ ^ 2) /
        (4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆)) := by
  cases R with
  | zero => exact absurd rfl hR
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy => mul_bound (Affine.Point.add_self_of_Y_eq hy)
    have hy0 : y ≠ 0 := by
      intro h0
      apply hy
      simp [Affine.negY, h0, h1, h3]
    have he := (Affine.equation_iff x y).mp h.1
    simp only [h1, h2, h3, zero_mul, add_zero] at he
    refine ⟨?_, ?_⟩
    · simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      rw [← he]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
    · rw [congrFun (Affine.Point.xRep_add_self_of_Y_ne h hy) 0]
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3]
      congr 1 <;> ring

private lemma addition_formula {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R S : W.toAffine.Point) (hR : R ≠ 0)
    (hS : S ≠ 0) (hx : R.xRep 0 ≠ S.xRep 0) :
    (R + S).xRep 0 = (2 * (R.xRep 0 + S.xRep 0) * (R.xRep 0 * S.xRep 0 + W.a₄) + 4 * W.a₆) /
      (R.xRep 0 - S.xRep 0) ^ 2 - (R - S).xRep 0 := by
  cases R with
  | zero => exact absurd rfl hR
  | some x₁ y₁ h₁ =>
  cases S with
  | zero => exact absurd rfl hS
  | some x₂ y₂ h₂ =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [congrFun (Affine.Point.xRep_add_of_X_ne h₁ h₂ hx) 0,
      congrFun (Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx) 0]
    have e₁ := (Affine.equation_iff x₁ y₁).mp h₁.1
    have e₂ := (Affine.equation_iff x₂ y₂).mp h₂.1
    simp only [h1, h2, h3, zero_mul, add_zero, zero_add, Matrix.cons_val_zero] at e₁ e₂ ⊢
    have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2 * e₁ + 2 * e₂

end heights_valuations_kahler

section Reduction

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma prePsi_valuation_difference (j₀ : ℤ) {t₀ : L} (ht : w.valuation L t₀ < 1) (n : ℤ)
    {a : L} (ha : w.valuation L a ≤ 1) :
    w.valuation L (((weierstrass_curve_j0_t j₀ t₀).preΨ n).eval a -
      ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ n).eval a) < 1 := by
  have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
  have ha' : a ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ha
  have hlift : ∀ u : (w.valuation L).integer, ((weierstrass_curve_j0_t j₀ (u : L)).preΨ n).eval a =
      ((((weierstrass_curve_j0_t j₀ u).preΨ n).eval ⟨a, ha'⟩ : (w.valuation L).integer) : L) := by
    intro u
    rw [show weierstrass_curve_j0_t j₀ (u : L) = (weierstrass_curve_j0_t j₀ u).map (w.valuation L).integer.subtype from
      (monomial_map_commutes (w.valuation L).integer.subtype j₀ u).symm, map_preΨ, eval_map]
    exact eval₂_at_apply (w.valuation L).integer.subtype ⟨a, ha'⟩
  have hq : ∀ u : (w.valuation L).integer,
      Ideal.Quotient.mk (valuation_ideal_maximal w) (((weierstrass_curve_j0_t j₀ u).preΨ n).eval ⟨a, ha'⟩) =
        ((weierstrass_curve_j0_t j₀ (Ideal.Quotient.mk (valuation_ideal_maximal w) u)).preΨ n).eval
          (Ideal.Quotient.mk (valuation_ideal_maximal w) ⟨a, ha'⟩) := by
    intro u
    rw [← monomial_map_commutes, map_preΨ, eval_map, eval₂_at_apply]
  have h0 : Ideal.Quotient.mk (valuation_ideal_maximal w) (⟨t₀, ht'⟩ : (w.valuation L).integer) =
      Ideal.Quotient.mk (valuation_ideal_maximal w) 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have key := Ideal.Quotient.eq.mp ((hq ⟨t₀, ht'⟩).trans ((congrArg
    (fun u => ((weierstrass_curve_j0_t j₀ u).preΨ n).eval (Ideal.Quotient.mk (valuation_ideal_maximal w) ⟨a, ha'⟩)) h0).trans
      (hq 0).symm))
  rw [hlift ⟨t₀, ht'⟩, show (0 : L) = ((0 : (w.valuation L).integer) : L) from rfl, hlift 0]
  exact key

private lemma existence_of_c_d_for_quartic_identity (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) {a : L}
    (ha : w.valuation L a ≤ 1) :
    ∃ c d : L, w.valuation L c ≤ 1 ∧ w.valuation L d ≤ 1 ∧
      c * (a ^ 4 - 2 * (weierstrass_curve_j0_t j₀ (0 : L)).a₄ * a ^ 2 - 8 * (weierstrass_curve_j0_t j₀ (0 : L)).a₆ * a +
        (weierstrass_curve_j0_t j₀ (0 : L)).a₄ ^ 2) +
      d * (4 * (a ^ 3 + (weierstrass_curve_j0_t j₀ (0 : L)).a₄ * a + (weierstrass_curve_j0_t j₀ (0 : L)).a₆)) = 104976 := by
  have hc := close_mod_one_refl w ha
  rcases hj with rfl | rfl
  · refine ⟨4 * a ^ 2, -(a ^ 3 + 486), ((close_mod_one_nat_at_least_two w 4).mul w (hc.pow w 2)).1,
      (((hc.pow w 3).add w (close_mod_one_nat_at_least_two w 486)).tag_negate w).1, ?_⟩
    rw [show weierstrass_curve_j0_t (0 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * 0, a₆ := -54 } from
      ite_eq_right (by norm_num)]
    dsimp only
    ring
  · refine ⟨4 * (36 - a ^ 2), a ^ 3 + 45 * a,
      ((close_mod_one_nat_at_least_two w 4).mul w ((close_mod_one_nat_at_least_two w 36).sub_2 w (hc.pow w 2))).1,
      ((hc.pow w 3).add w ((close_mod_one_nat_at_least_two w 45).mul w hc)).1, ?_⟩
    rw [show weierstrass_curve_j0_t (1728 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * 0 } from
      ite_eq_left rfl]
    dsimp only
    ring

end Reduction

theorem implication_chain_from_vanishing_to_approximation_main : division_polynomial_to_approximation := by
  intro h_log_bound_6 h_last_2 L _ _ w j₀ t₀ p s P hj hp p_ge_five hw ht hs homogeneous_submodule_as_span hP
  have : Fact p.Prime := ⟨hp⟩
  have h_not_in_ideal_2 : w.valuation L 6 * w.valuation L (p : L) = 1 := by rw [← map_mul]; exact hw
  have reduction_coordinate_height_dichotomy : w.valuation L 6 ≤ 1 := valuation_nat_le_one_valuation_height_bounds_5_4 w 6
  have hp1 : w.valuation L (p : L) = 1 :=
    product_eq_one_implies_eq_one_valuation_height_bounds_5 (valuation_nat_le_one_valuation_height_bounds_5_4 w p) reduction_coordinate_height_dichotomy (by rw [mul_comm]; exact h_not_in_ideal_2)
  have h_q_pow_le_t_2 : w.valuation L 6 = 1 :=
    product_eq_one_implies_eq_one_valuation_height_bounds_5 reduction_coordinate_height_dichotomy (valuation_nat_le_one_valuation_height_bounds_5_4 w p) h_not_in_ideal_2
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num]; exact h_q_pow_le_t_2
  have h2 : w.valuation L 2 = 1 := product_eq_one_implies_eq_one_valuation_height_bounds_5 (valuation_nat_le_one_valuation_height_bounds_5_4 w 2)
    (valuation_nat_le_one_valuation_height_bounds_5_4 w 3) h23
  have h3 : w.valuation L 3 = 1 := product_eq_one_implies_eq_one_valuation_height_bounds_5 (valuation_nat_le_one_valuation_height_bounds_5_4 w 3)
    (valuation_nat_le_one_valuation_height_bounds_5_4 w 2) (by rw [mul_comm]; exact h23)
  have h_det_norm_lower_bound : w.valuation L (104976 : L) = 1 := by
    rw [show (104976 : L) = 2 ^ 4 * 3 ^ 8 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ := polynomial_coefficients_vanish j₀ t₀
  obtain ⟨hb1, hb2, h_growth_bound_11⟩ := polynomial_coefficients_vanish j₀ (0 : L)
  have height_eq_one_when_in_ring : ∀ n : ℕ, 0 < n → t₀ ^ n ≠ 1 := fun n hn h => by
    have h' := congrArg (w.valuation L) h
    rw [map_pow, map_one] at h'
    exact (pow_lt_one₀ zero_le ht hn.ne').ne h'
  have hΔ := curve_discriminant_nonzero_char_zero j₀ t₀ height_eq_one_when_in_ring
  have h_ne_zero_right := curve_discriminant_nonzero_char_zero j₀ (0 : L) (fun n hn => by simp [zero_pow hn.ne'])
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htc : close_mod_one_relation w t₀ 0 := ⟨ht.le, by simp, by simpa using ht⟩
  have hA : close_mod_one_relation w (weierstrass_curve_j0_t j₀ t₀).a₄ (weierstrass_curve_j0_t j₀ (0 : L)).a₄ := by
    unfold weierstrass_curve_j0_t
    split_ifs
    · exact (close_mod_one_nat_at_least_two w 27).tag_negate w
    · simpa using ((close_mod_one_nat_at_least_two w 27).mul w htc).tag_negate w
  have hB : close_mod_one_relation w (weierstrass_curve_j0_t j₀ t₀).a₆ (weierstrass_curve_j0_t j₀ (0 : L)).a₆ := by
    unfold weierstrass_curve_j0_t
    split_ifs
    · simpa using ((close_mod_one_nat_at_least_two w 54).mul w htc).tag_negate w
    · exact (close_mod_one_nat_at_least_two w 54).tag_negate w
  have h_is_integral_4 : ∀ R : (weierstrass_curve_j0_t j₀ t₀).toAffine.Point, R ≠ 0 → p • R = 0 →
      w.valuation L (R.xRep 0) ≤ 1 := by
    intro R hR h_has_fderiv_2
    have bounded_integral_power_and_root := (h_log_bound_6 L (weierstrass_curve_j0_t j₀ t₀) R p hΔ hodd hpL hR).mp h_has_fderiv_2
    have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
    refine unit_leading_coeff_root_valuation w
      ((weierstrass_curve_j0_t j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).preΨ p) ?_ ?_
    · have w_pow_in_ring : (((p : ℤ) : (w.valuation L).integer)) ≠ 0 := by
        intro h
        apply hpL
        simpa using congrArg (fun u : (w.valuation L).integer => (u : L)) h
      rw [leadingCoeff_preΨ _ w_pow_in_ring,
        ite_eq_right (by simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd)]
      refine (Valuation.integer.integers (w.valuation L)).isUnit_of_one' ?_
      simpa using hp1
    · have e : (weierstrass_curve_j0_t j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).map
          (w.valuation L).integer.subtype = weierstrass_curve_j0_t j₀ t₀ := by
        rw [monomial_map_commutes]; rfl
      rw [← map_preΨ, e]
      exact bounded_integral_power_and_root
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have hpP : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have nonneg_product_5 : ∀ Q ∈ s, Q ≠ 0 → ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).eval (Q.xRep 0) = 0 :=
    fun Q hQ h_log_height_nonneg => (h_log_bound_6 L _ Q p h_ne_zero_right hodd hpL h_log_height_nonneg).mp (homogeneous_submodule_as_span Q hQ)
  have psi_zero_eq : (weierstrass_curve_j0_t j₀ (0 : L)).preΨ p ≠ 0 := preΨ_ne_zero _ (by exact_mod_cast hpL)
  have h_not_even : ¬ Even (p : ℤ) := by
    simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd
  have total_coeff_degree : ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [natDegree_preΨ _ (by exact_mod_cast hpL), ite_eq_right h_not_even]
    simp
  have hlc : ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).leadingCoeff = p := by
    rw [leadingCoeff_preΨ _ (by exact_mod_cast hpL), ite_eq_right h_not_even]
    simp
  have sub_mem_span : (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) ⊆
      ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots.toFinset := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hQ
    rw [Multiset.mem_toFinset, mem_roots psi_zero_eq]
    exact nonneg_product_5 Q hQ.1 hQ.2
  have last_component : (s.filter (· ≠ 0)).card ≤
      2 * ((s.filter (· ≠ 0)).image (fun Q => Q.xRep 0)).card := by
    apply Finset.card_le_mul_card_image _ 2
    intro x hx
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hx
    have hq_filter_right := (Finset.mem_filter.mp hQ₁).2
    calc _ ≤ ({Q₁, -Q₁} : Finset _).card := Finset.card_le_card (by
          intro Q hQ
          simp only [Finset.mem_filter] at hQ
          obtain ⟨⟨_, h_log_height_nonneg⟩, hx⟩ := hQ
          have hxr : Q.xRep = Q₁.xRep := by rw [point_x_coordinate h_log_height_nonneg, point_x_coordinate hq_filter_right, hx]
          rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr with h | h <;> simp [h])
      _ ≤ 2 := Finset.card_le_two
  have hcard : p ^ 2 - 1 ≤ (s.filter (· ≠ 0)).card := by
    have e1 := Finset.card_filter_add_card_filter_not (s := s) (fun Q => Q ≠ 0)
    have e2 : (s.filter (fun Q => ¬ Q ≠ 0)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      simp only [Finset.mem_filter, not_not] at ha hb
      rw [ha.2, hb.2])
    omega
  have hr1 := Multiset.toFinset_card_le ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots
  have norm_inv_two_real_le_one := card_roots' ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p)
  have h_cubic_identity := Finset.card_le_card sub_mem_span
  have hroots : Multiset.card ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots =
      ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).natDegree := by
    rw [total_coeff_degree] at norm_inv_two_real_le_one ⊢
    omega
  have h_t_filter_eq : ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots.toFinset =
      (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) :=
    (Finset.eq_of_subset_of_card_le sub_mem_span (by rw [total_coeff_degree] at norm_inv_two_real_le_one; omega)).symm
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hxP := h_is_integral_4 P hP0 hpP
  obtain ⟨P₀, choose_witness_3, h_p_ne_zero_2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ : ∃ Q ∈ s, Q ≠ 0 ∧ w.valuation L (P.xRep 0 - Q.xRep 0) < 1 := by
    have hd := prePsi_valuation_difference w j₀ ht (p : ℤ) hxP
    rw [(h_log_bound_6 L (weierstrass_curve_j0_t j₀ t₀) P p hΔ hodd hpL hP0).mp hpP, zero_sub, Valuation.map_neg,
      ← hsplit, eval_mul, eval_C, hlc, map_mul, hp1, one_mul, eval_multiset_prod] at hd
    have hmem : ∀ x ∈ ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots,
        ∃ Q ∈ s, Q ≠ 0 ∧ Q.xRep 0 = x := by
      intro x hx
      have hx' : x ∈ ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots.toFinset := Multiset.mem_toFinset.mpr hx
      rw [h_t_filter_eq] at hx'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx'
      rw [Finset.mem_filter] at hQ
      exact ⟨Q, hQ.1, hQ.2, rfl⟩
    have hint : ∀ x ∈ ((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).roots, w.valuation L (P.xRep 0 - x) ≤ 1 := by
      intro x hx
      obtain ⟨Q, hQ, h_log_height_nonneg, rfl⟩ := hmem x hx
      have hQi := (h_last_2 L w j₀ p s hj hp p_ge_five hw hs homogeneous_submodule_as_span Q Q (homogeneous_submodule_as_span Q hQ) (homogeneous_submodule_as_span Q hQ) h_log_height_nonneg).1
      exact ((close_mod_one_refl w hxP).sub_2 w (close_mod_one_refl w hQi)).1
    obtain ⟨x, hx, hxv⟩ := prod_valuation_lt_one_exists w _ (fun x => P.xRep 0 - x) hint
      (by simpa [Multiset.map_map, Function.comp_def] using hd)
    obtain ⟨Q, hQ, h_log_height_nonneg, rfl⟩ := hmem x hx
    exact ⟨Q, hQ, h_log_height_nonneg, hxv⟩
  have h_submodule_as_span := homogeneous_submodule_as_span P₀ choose_witness_3
  have h_add_order_2 : addOrderOf P₀ = p := addOrderOf_eq_prime h_submodule_as_span h_p_ne_zero_2
  refine ⟨P₀, h_add_order_2, ?_⟩
  have transition_matrix_existence : ∀ k, 0 < k → k < p → k • P ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (hP ▸ hk)
  have h_scalar_ne_zero : ∀ k, 0 < k → k < p → k • P₀ ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (h_add_order_2 ▸ hk)
  have hkp : ∀ k : ℕ, p • (k • P) = 0 := fun k => by rw [smul_comm, hpP, smul_zero]
  have h_smul_zero : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by rw [smul_comm, h_submodule_as_span, smul_zero]
  have hsep := h_last_2 L w j₀ p s hj hp p_ge_five hw hs homogeneous_submodule_as_span
  have hxi : ∀ k, 0 < k → k < p → w.valuation L ((k • P).xRep 0) ≤ 1 :=
    fun k h0 hk => h_is_integral_4 _ (transition_matrix_existence k h0 hk) (hkp k)
  have hyi : ∀ k, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 :=
    fun k h0 hk => (hsep _ _ (h_smul_zero k) h_submodule_as_span (h_scalar_ne_zero k h0 hk)).1
  have hc1 : close_mod_one_relation w (P.xRep 0) (P₀.xRep 0) :=
    ⟨hxP, (hsep _ _ h_submodule_as_span h_submodule_as_span h_p_ne_zero_2).1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
  have two_p_ne_zero : P + P ≠ 0 := by rw [← two_nsmul]; exact transition_matrix_existence 2 (by norm_num) (by omega)
  have h_nonzero_sum : P₀ + P₀ ≠ 0 := by rw [← two_nsmul]; exact h_scalar_ne_zero 2 (by norm_num) (by omega)
  have hx2 := doubling_formula (weierstrass_curve_j0_t j₀ t₀) imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication P hP0 two_p_ne_zero
  have hy2 := doubling_formula (weierstrass_curve_j0_t j₀ (0 : L)) hb1 hb2 h_growth_bound_11 P₀ h_p_ne_zero_2 h_nonzero_sum
  have hD0 : w.valuation L (4 * (P₀.xRep 0 ^ 3 + (weierstrass_curve_j0_t j₀ (0 : L)).a₄ * P₀.xRep 0 +
      (weierstrass_curve_j0_t j₀ (0 : L)).a₆)) = 1 := by
    have d_is_integral := ((close_mod_one_nat_at_least_two w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)).2.1
    refine le_antisymm d_is_integral (not_lt.mp fun hlt => ?_)
    have valuation_bound_8 : w.valuation L ((P₀ + P₀).xRep 0) ≤ 1 := by
      rw [← two_nsmul]; exact hyi 2 (by norm_num) (by omega)
    have hN : w.valuation L (P₀.xRep 0 ^ 4 - 2 * (weierstrass_curve_j0_t j₀ (0 : L)).a₄ * P₀.xRep 0 ^ 2 -
        8 * (weierstrass_curve_j0_t j₀ (0 : L)).a₆ * P₀.xRep 0 + (weierstrass_curve_j0_t j₀ (0 : L)).a₄ ^ 2) < 1 := by
      rw [eq_div_iff hy2.1] at hy2
      rw [← hy2.2, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' valuation_bound_8) hlt
    obtain ⟨c, d, hc, hd, hcd⟩ := existence_of_c_d_for_quartic_identity w j₀ hj hc1.2.1
    have : w.valuation L (104976 : L) < 1 := by
      rw [← hcd]
      refine (w.valuation L).map_add_lt ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hN
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hd) hlt
    rw [h_det_norm_lower_bound] at this
    exact lt_irrefl _ this
  have norm_inv_two_complex_le_one : close_mod_one_relation w ((2 • P).xRep 0) ((2 • P₀).xRep 0) := by
    rw [two_nsmul, two_nsmul, hx2.2, hy2.2]
    refine close_mod_one_relation.log_level_div w ?_ ?_ hD0
    · exact ((((hc1.pow w 4).sub_2 w (((close_mod_one_nat_at_least_two w 2).mul w hA).mul w (hc1.pow w 2))).sub_2 w
        (((close_mod_one_nat_at_least_two w 8).mul w hB).mul w hc1)).add w (hA.pow w 2))
    · exact (close_mod_one_nat_at_least_two w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)
  have reduce_polynomial_identity_to_S : ∀ m, 1 ≤ m → m + 2 < p → close_mod_one_relation w ((m • P).xRep 0) ((m • P₀).xRep 0) →
      close_mod_one_relation w (((m + 1) • P).xRep 0) (((m + 1) • P₀).xRep 0) →
      close_mod_one_relation w (((m + 2) • P).xRep 0) (((m + 2) • P₀).xRep 0) := by
    intro m hm hmp preservation valuation_ideal_cond
    have hne1 : P₀ ≠ (m + 1) • P₀ := by
      intro h
      have h' : 1 • P₀ = (m + 1) • P₀ := by rw [one_nsmul]; exact h
      rw [nsmul_eq_nsmul_iff_modEq, h_add_order_2] at h'
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega
    have hne2 : P₀ ≠ -((m + 1) • P₀) := by
      intro h
      have h' : (m + 2) • P₀ = 0 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, succ_nsmul', eq_neg_iff_add_eq_zero.mp h]
      have := Nat.le_of_dvd (by omega) (h_add_order_2 ▸ addOrderOf_dvd_of_nsmul_eq_zero h')
      omega
    have hu : w.valuation L (((m + 1) • P₀).xRep 0 - P₀.xRep 0) = 1 :=
      (hsep _ _ (h_smul_zero (m + 1)) h_submodule_as_span (h_scalar_ne_zero (m + 1) (by omega) (by omega))).2.2 h_p_ne_zero_2 hne1 hne2
    have hu' : w.valuation L (((m + 1) • P).xRep 0 - P.xRep 0) = 1 :=
      valuation_ideal_cond.equiv_valuation_diff w hc1 hu
    have kernel_nonzero : ((m + 1) • P).xRep 0 ≠ P.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu'; exact zero_ne_one hu'
    have h_measure_bound : ((m + 1) • P₀).xRep 0 ≠ P₀.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu; exact zero_ne_one hu
    have e1 : (m + 1) • P + P = (m + 2) • P := (succ_nsmul P (m + 1)).symm
    have e2 : (m + 1) • P - P = m • P := by rw [succ_nsmul, add_sub_cancel_right]
    have h_finrank_sum_eq : (m + 1) • P₀ + P₀ = (m + 2) • P₀ := (succ_nsmul P₀ (m + 1)).symm
    have finrank_dual_sum : (m + 1) • P₀ - P₀ = m • P₀ := by rw [succ_nsmul, add_sub_cancel_right]
    have hs1 := addition_formula (weierstrass_curve_j0_t j₀ t₀) imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication ((m + 1) • P) P
      (transition_matrix_existence (m + 1) (by omega) (by omega)) hP0 kernel_nonzero
    have hs0 := addition_formula (weierstrass_curve_j0_t j₀ (0 : L)) hb1 hb2 h_growth_bound_11 ((m + 1) • P₀) P₀
      (h_scalar_ne_zero (m + 1) (by omega) (by omega)) h_p_ne_zero_2 h_measure_bound
    rw [e1, e2] at hs1
    rw [h_finrank_sum_eq, finrank_dual_sum] at hs0
    rw [hs1, hs0]
    refine close_mod_one_relation.sub_2 w (close_mod_one_relation.log_level_div w ?_ ((valuation_ideal_cond.sub_2 w hc1).pow w 2) (by rw [map_pow, hu, one_pow]))
      preservation
    exact (((close_mod_one_nat_at_least_two w 2).mul w (valuation_ideal_cond.add w hc1)).mul w ((valuation_ideal_cond.mul w hc1).add w hA)).add w
      ((close_mod_one_nat_at_least_two w 4).mul w hB)
  have hind : ∀ n, n + 2 < p → close_mod_one_relation w (((n + 1) • P).xRep 0) (((n + 1) • P₀).xRep 0) ∧
      close_mod_one_relation w (((n + 2) • P).xRep 0) (((n + 2) • P₀).xRep 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using hc1, by simpa using norm_inv_two_complex_le_one⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have := reduce_polynomial_identity_to_S (n + 1) (by omega) (by omega) h1 h2
      rwa [show n + 1 + 2 = n + 1 + 1 + 1 by rfl] at this ⊢
  intro k h_zero_ne_k intro_hyp_4
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    simpa using hc1.2.2
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact (hind n intro_hyp_4).2.2.2

end valuation_height_bounds_4
