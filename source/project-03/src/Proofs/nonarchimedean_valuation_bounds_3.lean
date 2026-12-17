import Proofs.elliptic_curve_height_bound

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace nonarchimedean_valuation_bounds

open Polynomial

variable {F : Type} [Field F]

lemma val_lt_one_mul_integral {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hb

lemma val_lt_one_add {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a + b) < 1 :=
  v.map_add_lt ha hb

lemma val_lt_one_sub {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact val_lt_one_add ha (by rwa [Valuation.map_neg])

lemma valuation_add_le_one_nonarchimedean_valuation_bounds_3 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a + b) ≤ 1 :=
  (v.map_add a b).trans (max_le ha hb)

lemma valuation_sub_le_one_nonarchimedean_valuation_bounds_3 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact valuation_add_le_one_nonarchimedean_valuation_bounds_3 ha (by rwa [Valuation.map_neg])

lemma valuation_pow_le_one_nonarchimedean_valuation_bounds_3 {v : Valuation F ℝ≥0} {a : F} (ha : v a ≤ 1) (k : ℕ) : v (a ^ k) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le ha

lemma valuation_mul_le_one_nonarchimedean_valuation_bounds_3 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

lemma valuation_root_le_one {v : Valuation F ℝ≥0} (q : F[X]) (d : ℕ) (total_coeff_degree : q.natDegree ≤ d)
    (hc : ∀ i, v (q.coeff i) ≤ 1) (hd : v (q.coeff d) = 1) {z : F} (hz : q.eval z = 0) :
    v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hpos : v z ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le total_coeff_degree), Finset.sum_range_succ] at hz
  have htop : v (q.coeff d * z ^ d) = v z ^ d := by rw [map_mul, hd, one_mul, map_pow]
  have h_prod_bound_2 : v (∑ i ∈ Finset.range d, q.coeff i * z ^ i) < v (q.coeff d * z ^ d) := by
    rw [htop]
    refine Valuation.map_sum_lt v hpos fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i) * v z ^ i ≤ 1 * v z ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v z ^ i := one_mul _
      _ < v z ^ d := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have := Valuation.map_add_eq_of_lt_right v h_prod_bound_2
  rw [hz, map_zero, htop] at this
  exact hpos this.symm

lemma valuation_quadratic_root_le_one {v : Valuation F ℝ≥0} {z b c : F} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : z ^ 2 + b * z + c = 0) : v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : v (b * z + c) ≤ v z := by
    refine (v.map_add _ _).trans (max_le ?_ (hc.trans hlt.le))
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le hb
  have h2 : v (z ^ 2) = v (b * z + c) := by
    rw [show z ^ 2 = -(b * z + c) by linear_combination h, Valuation.map_neg]
  rw [map_pow] at h2
  have h3 : v z < v z ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hlt) hlt
  exact absurd (h2 ▸ h1) (not_le.mpr h3)

def pp {R : Type*} [CommRing R] (a1 A2 coeff_map_ideal_image homogeneous_ideal_membership : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * a1 * homogeneous_ideal_membership - (a1 ^ 2 + 4 * A2) ^ 2 * A2 * coeff_map_ideal_image
    - 8 * a1 * (2 * homogeneous_ideal_membership + a1 * coeff_map_ideal_image) ^ 2 - 27 * coeff_map_ideal_image ^ 3
    + 9 * (a1 ^ 2 + 4 * A2) * (2 * homogeneous_ideal_membership + a1 * coeff_map_ideal_image) * coeff_map_ideal_image

def int_pair_to_rat_pair {R : Type*} [CommRing R] (a1 A2 coeff_map_ideal_image homogeneous_ideal_membership : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * homogeneous_ideal_membership - 16 * (2 * homogeneous_ideal_membership + a1 * coeff_map_ideal_image) ^ 2

lemma weierstrass_discriminant_identity {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R)
    (h : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.Δ = (2 * y + W.a₁ * x + W.a₃) *
        pp W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        int_pair_to_rat_pair W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, pp, int_pair_to_rat_pair]
  linear_combination (-(-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 3
    - 216 * (2 * y + W.a₁ * x + W.a₃) ^ 2
    - 432 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - y ^ 2 - W.a₁ * x * y - W.a₃ * y)
    + 36 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x))
      * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
        + W.a₁ * (2 * y + W.a₁ * x + W.a₃)))) * h

lemma valuation_pp_le_one {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (pp a b c d) ≤ 1 := by
  have e : v.integer.subtype (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      pp a b c d := by
    simp only [pp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma valuation_le_one_nonarchimedean_valuation_bounds_3 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (int_pair_to_rat_pair a b c d) ≤ 1 := by
  have e : v.integer.subtype (int_pair_to_rat_pair (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      int_pair_to_rat_pair a b c d := by
    simp only [int_pair_to_rat_pair, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (int_pair_to_rat_pair (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma valuation_int_map_le_one (v : Valuation F ℝ≥0) (k : ℤ) : v (algebraMap ℤ F k) ≤ 1 := by
  rw [eq_intCast]
  exact intCast_mem v.integer k

lemma torsion_point_valuation_bound_nonarchimedean_valuation_bounds_3 [DecidableEq F] (hN : valuation_height_bounds_3.division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_3) {v : Valuation F ℝ≥0}
    (W : WeierstrassCurve ℤ) (n : ℕ) (hn : v (n : F) = 1) {x y : F}
    (h : (W.baseChange F).toAffine.Nonsingular x y) (hP : n • Affine.Point.some x y h = 0) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  have hP' : (n : ℤ) • Affine.Point.some x y h = 0 := by rw [natCast_zsmul]; exact hP
  have h0 := ((hN F (W.baseChange F) x y h n).1).1 (by convert hP')
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq] at h0
  have hx : v x ≤ 1 := by
    refine valuation_root_le_one (((W.ΨSq n).map (algebraMap ℤ F))) ((n : ℤ).natAbs ^ 2 - 1)
      ((Polynomial.natDegree_map_le).trans (W.natDegree_ΨSq_le n)) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]; exact valuation_int_map_le_one v _
    · rw [Polynomial.coeff_map, WeierstrassCurve.coeff_ΨSq]
      simp [hn]
    · exact h0
  refine ⟨hx, ?_⟩
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := valuation_int_map_le_one v
  refine valuation_quadratic_root_le_one (b := (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
    (c := -(x ^ 3 + (W.baseChange F).a₂ * x ^ 2 + (W.baseChange F).a₄ * x
      + (W.baseChange F).a₆)) (valuation_add_le_one_nonarchimedean_valuation_bounds_3 (valuation_mul_le_one_nonarchimedean_valuation_bounds_3 (ha _) hx) (ha _)) ?_ (by linear_combination heq)
  rw [Valuation.map_neg]
  exact valuation_add_le_one_nonarchimedean_valuation_bounds_3 (valuation_add_le_one_nonarchimedean_valuation_bounds_3 (valuation_add_le_one_nonarchimedean_valuation_bounds_3 (valuation_pow_le_one_nonarchimedean_valuation_bounds_3 hx 3) (valuation_mul_le_one_nonarchimedean_valuation_bounds_3 (ha _) (valuation_pow_le_one_nonarchimedean_valuation_bounds_3 hx 2)))
    (valuation_mul_le_one_nonarchimedean_valuation_bounds_3 (ha _) hx)) (ha _)

end nonarchimedean_valuation_bounds

theorem nonarchimedean_valuation_bounds : implies_valuation_torsion_uniqueness := by
  intro hN F _ _ v W n x y x' y' h h' hΔ hn hP
  refine ⟨nonarchimedean_valuation_bounds.torsion_point_valuation_bound_nonarchimedean_valuation_bounds_3 hN W n hn h hP, fun hP' hdx hdy => ?_⟩
  obtain ⟨hx, hy⟩ := nonarchimedean_valuation_bounds.torsion_point_valuation_bound_nonarchimedean_valuation_bounds_3 hN W n hn h hP
  obtain ⟨hx', hy'⟩ := nonarchimedean_valuation_bounds.torsion_point_valuation_bound_nonarchimedean_valuation_bounds_3 hN W n hn h' hP'
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := nonarchimedean_valuation_bounds.valuation_int_map_le_one v
  have h1 : v (W.baseChange F).a₁ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁]; exact ha _
  have h2 : v (W.baseChange F).a₂ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂]; exact ha _
  have h3 : v (W.baseChange F).a₃ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃]; exact ha _
  have h4 : v (W.baseChange F).a₄ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]; exact ha _
  by_contra kernel_nonzero
  have hxy : ¬(x = x' ∧
      y = (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y')) := by
    rw [WeierstrassCurve.Affine.negY_negY]
    exact fun e => kernel_nonzero ⟨e.1.symm, e.2.symm⟩
  have hsum : n • Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h
      ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h') hxy) = 0 := by
    rw [← Affine.Point.add_some hxy (h₁ := h)
        (h₂ := (WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h'),
      ← Affine.Point.neg_some h', smul_add, smul_neg, hP, hP',
      neg_zero, add_zero]
  have hx3 := (nonarchimedean_valuation_bounds.torsion_point_valuation_bound_nonarchimedean_valuation_bounds_3 hN W n hn _ hsum).1
  set ℓ := (W.baseChange F).toAffine.slope x x' y ((W.baseChange F).toAffine.negY x' y') with h_lift_sum
  have hℓ : v ℓ ≤ 1 := by
    refine nonarchimedean_valuation_bounds.valuation_quadratic_root_le_one (b := (W.baseChange F).a₁)
      (c := -((W.baseChange F).toAffine.addX x x' ℓ + (W.baseChange F).a₂ + x + x')) h1 ?_ ?_
    · rw [Valuation.map_neg]
      exact nonarchimedean_valuation_bounds.valuation_add_le_one_nonarchimedean_valuation_bounds_3 (nonarchimedean_valuation_bounds.valuation_add_le_one_nonarchimedean_valuation_bounds_3
        (nonarchimedean_valuation_bounds.valuation_add_le_one_nonarchimedean_valuation_bounds_3 hx3 h2) hx) hx'
    · simp only [WeierstrassCurve.Affine.addX]
      ring
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have heq' := (WeierstrassCurve.Affine.equation_iff x' y').mp h'.1
  have h_j_bound_2 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 ∧
      v (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
        - (W.baseChange F).a₁ * y) < 1 := by
    have h_degree_bound_17 : v (x - x') < 1 := by rwa [Valuation.map_sub_swap]
    by_cases hX : x = x'
    · have y_ne_zero_2 : y ≠ y' := fun e => kernel_nonzero ⟨hX.symm, e.symm⟩
      have h_y_eq : y = (W.baseChange F).toAffine.negY x' y' :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 h'.1 hX).resolve_left y_ne_zero_2
      have coeff_map_2 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ = -(y' - y) := by
        simp only [WeierstrassCurve.Affine.negY] at h_y_eq
        linear_combination h_y_eq + (W.baseChange F).a₁ * hX
      have h_unit_valuation_2 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rwa [coeff_map_2, Valuation.map_neg]
      have h_valid_configuration : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ ≠ 0 := by
        rw [coeff_map_2, neg_ne_zero, sub_ne_zero]
        exact fun e => y_ne_zero_2 e.symm
      have h_y_pow_ne_zero : y ≠ (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y') := by
        rw [WeierstrassCurve.Affine.negY_negY]; exact y_ne_zero_2
      have group_action_jet_smoothness := WeierstrassCurve.Affine.slope_of_Y_ne hX h_y_pow_ne_zero
      rw [← h_lift_sum] at group_action_jet_smoothness
      have hden : y - (W.baseChange F).toAffine.negY x y =
          2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ := by
        simp only [WeierstrassCurve.Affine.negY]; ring
      rw [hden] at group_action_jet_smoothness
      have homogeneous_ideal_mem : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y =
            ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) := by
        rw [group_action_jet_smoothness, div_mul_cancel₀ _ h_valid_configuration]
      exact ⟨h_unit_valuation_2, by rw [homogeneous_ideal_mem]; exact nonarchimedean_valuation_bounds.val_lt_one_mul_integral hℓ h_unit_valuation_2⟩
    · have hd : x - x' ≠ 0 := sub_ne_zero.mpr hX
      have group_action_jet_smoothness := WeierstrassCurve.Affine.slope_of_X_ne (W := (W.baseChange F).toAffine)
        (y₁ := y) (y₂ := (W.baseChange F).toAffine.negY x' y') hX
      rw [← h_lift_sum] at group_action_jet_smoothness
      have hl : ℓ * (x - x') = y - (W.baseChange F).toAffine.negY x' y' := by
        rw [group_action_jet_smoothness, div_mul_cancel₀ _ hd]
      have h_destructured_2 : (W.baseChange F).toAffine.negY x' y' = y + ℓ * (x' - x) := by
        linear_combination hl
      have h_spec_result := (WeierstrassCurve.Affine.equation_iff _ _).mp
        ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h').1
      rw [h_destructured_2] at h_spec_result
      simp only [WeierstrassCurve.Affine.negY] at hl
      have coeff_map_2 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ =
          ℓ * (x - x') - (y' - y) - (W.baseChange F).a₁ * (x' - x) := by
        linear_combination -hl
      have h_unit_valuation_2 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rw [coeff_map_2]
        exact nonarchimedean_valuation_bounds.val_lt_one_sub (nonarchimedean_valuation_bounds.val_lt_one_sub
          (nonarchimedean_valuation_bounds.val_lt_one_mul_integral hℓ h_degree_bound_17) hdy) (nonarchimedean_valuation_bounds.val_lt_one_mul_integral h1 hdx)
      have v_le_bound_expr : (x' - x) * (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y - ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          - (x' - x) * (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂))
          = 0 := by
        linear_combination heq - h_spec_result
      have homogeneous_ideal_mem := (mul_eq_zero.mp v_le_bound_expr).resolve_left (sub_ne_zero.mpr (Ne.symm hX))
      have h_quadratic_expr : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y = ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          + (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂)
            * (x' - x) := by
        linear_combination homogeneous_ideal_mem
      refine ⟨h_unit_valuation_2, ?_⟩
      rw [h_quadratic_expr]
      refine nonarchimedean_valuation_bounds.val_lt_one_add (nonarchimedean_valuation_bounds.val_lt_one_mul_integral hℓ h_unit_valuation_2)
        (nonarchimedean_valuation_bounds.val_lt_one_mul_integral ?_ hdx)
      have three_x_le_j : v (3 * x) ≤ 1 :=
        nonarchimedean_valuation_bounds.valuation_mul_le_one_nonarchimedean_valuation_bounds_3 (by simpa using nonarchimedean_valuation_bounds.valuation_int_map_le_one v 3) hx
      exact nonarchimedean_valuation_bounds.valuation_sub_le_one_nonarchimedean_valuation_bounds_3 (nonarchimedean_valuation_bounds.valuation_sub_le_one_nonarchimedean_valuation_bounds_3 (nonarchimedean_valuation_bounds.valuation_sub_le_one_nonarchimedean_valuation_bounds_3
        (nonarchimedean_valuation_bounds.valuation_add_le_one_nonarchimedean_valuation_bounds_3 (nonarchimedean_valuation_bounds.valuation_pow_le_one_nonarchimedean_valuation_bounds_3 hℓ 2)
          (nonarchimedean_valuation_bounds.valuation_mul_le_one_nonarchimedean_valuation_bounds_3 h1 hℓ)) three_x_le_j) (nonarchimedean_valuation_bounds.valuation_sub_le_one_nonarchimedean_valuation_bounds_3 hx' hx)) h2
  have hD := nonarchimedean_valuation_bounds.weierstrass_discriminant_identity (W.baseChange F) x y heq
  have delta_ne_zero_4 : (W.baseChange F).Δ = algebraMap ℤ F W.Δ := WeierstrassCurve.map_Δ _ _
  rw [delta_ne_zero_4, eq_intCast] at hD
  have hA2 : v ((W.baseChange F).a₂ + 3 * x) ≤ 1 := nonarchimedean_valuation_bounds.valuation_add_le_one_nonarchimedean_valuation_bounds_3 h2
    (nonarchimedean_valuation_bounds.valuation_mul_le_one_nonarchimedean_valuation_bounds_3 (by simpa using nonarchimedean_valuation_bounds.valuation_int_map_le_one v 3) hx)
  have hpp := nonarchimedean_valuation_bounds.valuation_pp_le_one h1 hA2 h_j_bound_2.1.le h_j_bound_2.2.le
  have h_eq_q := nonarchimedean_valuation_bounds.valuation_le_one_nonarchimedean_valuation_bounds_3 h1 hA2 h_j_bound_2.1.le h_j_bound_2.2.le
  have hlt : v ((W.Δ : ℤ) : F) < 1 := by
    rw [hD]
    refine nonarchimedean_valuation_bounds.val_lt_one_add ?_ ?_
    · rw [mul_comm]
      exact nonarchimedean_valuation_bounds.val_lt_one_mul_integral hpp h_j_bound_2.1
    · rw [mul_comm]
      exact nonarchimedean_valuation_bounds.val_lt_one_mul_integral h_eq_q h_j_bound_2.2
  rw [hΔ] at hlt
  exact lt_irrefl _ hlt

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
