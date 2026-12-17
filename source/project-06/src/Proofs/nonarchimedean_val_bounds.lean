module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_val_add_le_valuation_height_bounds_5_2 (boolean_component_weight : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (boolean_component_weight x y).trans (max_le hx hy)

private lemma nonarchimedean_val_sub_le_valuation_height_bounds_5_2 (boolean_component_weight : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight hx (by rwa [v.map_neg])

private lemma nonarchimedean_val_sub_eq (boolean_component_weight : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := boolean_component_weight)

theorem general_valuation_implies_large_small_case : general_implies_large_small := by
  classical
  intro h_log_house_bound_9 K _ v W boolean_component_weight ⟨hb₂, h_3, coefficients_integral, coeff_integrality, h_w_last⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with h_def_4
  have hβ : 0 < β := v.pos h_w_last
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_def_4, Real.sqrt_lt' one_pos, one_pow]; exact coeff_integrality
  have h_r_le_r_prime : r ^ 2 = β := Real.sq_sqrt hβ.le
  have beta_is_root : β ≤ r := by nlinarith
  have hpos : ∀ R, local_height_point v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have integral_valued_implies_bounded_denominator : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have local_height_eq : local_height_point v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : local_height_point v W (P + Q) = q ∧ local_height_point v W (P - Q) = q by
    have h_height_eq_2 : local_height_point v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have h_beta_exists : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [valuation_xcoord_multiset_identity, h.1, h.2, h_height_eq_2, local_height_eq, min_eq_right integral_valued_implies_bounded_denominator.le, max_eq_left integral_valued_implies_bounded_denominator.le, div_one,
      one_mul, max_eq_left h_beta_exists]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨local_height_eq, local_height_eq⟩
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := h_log_house_bound_9 K v W boolean_component_weight P Q hP0 h_log_height_nonneg_2 _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have main_implication_one_holds_number_theoretic_transfer : a ≤ a ^ 2 := by nlinarith
  have h_a_sq_ge_one : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [nonarchimedean_val_sub_eq boolean_component_weight hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have lin_diff_eq : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight (nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight ?_ ?_) (le_mul_of_one_le_right hβ.le h_a_sq_ge_one)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right h_3 (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul coefficients_integral hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer hβ.le)
  have H_product_rule : weierstrass_chord_product_sq W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold weierstrass_chord_product_sq
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight v.map_one.le v.map_one.le
  have ht : v (weierstrass_chord_sum_expr W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have term_cazdag : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold weierstrass_chord_sum_expr
    refine nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight (nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight (nonarchimedean_val_add_le_valuation_height_bounds_5_2 boolean_component_weight ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right main_implication_one_holds_number_theoretic_transfer hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul h_3 hsum (v.nonneg _) hβ.le, mul_le_mul beta_is_root main_implication_one_holds_number_theoretic_transfer ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le h_a_sq_ge_one]
  rcases lt_or_ge r b with computable_bound_existence_established | commutator_in_r
  · have hqb : q = b := max_eq_left computable_bound_existence_established.le
    have h_bounded_height_3 : β < b ^ 2 := by nlinarith [mul_lt_mul'' computable_bound_existence_established computable_bound_existence_established hr.le hr.le]
    have hs : v (weierstrass_chord_product_sq W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [H_product_rule, nonarchimedean_val_sub_eq boolean_component_weight, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left h_bounded_height_3 (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left integral_valued_implies_bounded_denominator.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right commutator_in_r
    have hs : v (weierstrass_chord_product_sq W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [H_product_rule, hu, hqr, h_r_le_r_prime]
      refine nonarchimedean_val_sub_le_valuation_height_bounds_5_2 boolean_component_weight ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul commutator_in_r commutator_in_r hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have local_height_eq_q : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → local_height_point v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨local_height_eq_q _ hA, local_height_eq_q _ hB⟩

end valuation_height_bounds_3
