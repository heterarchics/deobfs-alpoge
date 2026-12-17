module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_triangle_inequality_strict (boolean_component_weight : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x < c)
    (hy : v y < c) : v (x + y) < c :=
  (boolean_component_weight x y).trans_lt (max_lt hx hy)

private lemma nonarchimedean_valuation_sum_dominant (boolean_component_weight : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  boolean_component_weight.add_eq_left_of_lt (fun z ↦ v.map_neg z) h

private lemma nonarchimedean_valuation_diff_le_max (boolean_component_weight : IsNonarchimedean v) (x y : K) : v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using boolean_component_weight x (-y)

private lemma nonarchimedean_valuation_diff_eq_max (boolean_component_weight : IsNonarchimedean v) {x y : K} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, boolean_component_weight.add_eq_max_of_ne (fun z ↦ v.map_neg z) (by rwa [v.map_neg]),
    v.map_neg]

theorem nonarchimedean_valuation_properties_bundle : valuation_addition_implies_intermediate_case := by
  classical
  intro h_log_house_bound_4 K _ v W boolean_component_weight ⟨hb₂, h_4, coefficients_integral, coeff_integrality, h_w_last⟩ P Q computable_bound_existence_established hba imaginary_part_inequality
  have kernel_nonzero (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨-, -, hroots, house_zero_eq_zero_house_function_and_theta_polynomials, -⟩ :=
    h_log_house_bound_4 K v W boolean_component_weight P Q (kernel_nonzero P imaginary_part_inequality) (kernel_nonzero Q (hba.trans_lt imaginary_part_inequality)) _ _ _ _ _ rfl rfl rfl rfl rfl
  set A := v ((P + Q).xRep 0)
  set B := v ((P - Q).xRep 0)
  set β := v W.b₈
  set r := √β with h_def_3
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  set s := v (weierstrass_chord_product_sq W x y)
  set t := v (weierstrass_chord_sum_expr W x y)
  set u := v (x - y) ^ 2 with hu_def
  set c : ℝ → ℝ := fun z ↦ max (min z 1) r with hc
  have hpos (R : W.toAffine.Point) : local_height_point v W R = c (v (R.xRep 0)) := rfl
  have hβ : 0 < β := v.pos h_w_last
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_def_3, Real.sqrt_lt' one_pos, one_pow]; exact coeff_integrality
  have h_r_le_r_prime : r ^ 2 = β := Real.sq_sqrt hβ.le
  have corollary_Q : 0 < b := hr.trans computable_bound_existence_established
  have ha0 : 0 < a := corollary_Q.trans_le hba
  have h_mul_eq_one_2 : 0 < a * b := mul_pos ha0 corollary_Q
  have beta_lt_b : β < b := by nlinarith
  have h_bounded_height_3 : β < b ^ 2 := by nlinarith
  have h_beta_lt_ab : β < a * b := h_bounded_height_3.trans_le (by nlinarith)
  have h_embedding_prop : a * b < 1 := by nlinarith
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := (boolean_component_weight x y).trans (max_le le_rfl hba)
  have htwo : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using boolean_component_weight 1 1
  have ht : t = a * b := by
    have h : weierstrass_chord_sum_expr W x y =
        W.b₂ * (x * y) + (2 * (x + y) * (x * y) + W.b₄ * (x + y) + W.b₆) := by
      unfold weierstrass_chord_sum_expr
      ring
    have hlead : v (W.b₂ * (x * y)) = a * b := by rw [v.map_mul, hb₂, one_mul, hxy]
    change v (weierstrass_chord_sum_expr W x y) = a * b
    rw [h, nonarchimedean_valuation_sum_dominant boolean_component_weight, hlead]
    rw [hlead]
    refine nonarchimedean_triangle_inequality_strict boolean_component_weight (nonarchimedean_triangle_inequality_strict boolean_component_weight ?_ ?_) (coefficients_integral.trans_lt h_beta_lt_ab)
    · have h2 := mul_le_mul htwo hsum (v.nonneg _) zero_le_one
      rw [v.map_mul, v.map_mul, hxy]
      nlinarith
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_4 hsum (v.nonneg _) hβ.le]
  have lin_diff_eq : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) = β := by
    rw [add_comm, nonarchimedean_valuation_sum_dominant boolean_component_weight]
    refine nonarchimedean_triangle_inequality_strict boolean_component_weight ?_ ?_
    · rw [v.map_mul, hxy]
      nlinarith [mul_le_mul_of_nonneg_right h_4 h_mul_eq_one_2.le]
    · rw [v.map_mul]
      nlinarith [mul_le_mul coefficients_integral hsum (v.nonneg _) hβ.le]
  have H_product_rule : weierstrass_chord_product_sq W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold weierstrass_chord_product_sq
    ring
  have hsq : v ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, hxy]
  have hsle : s ≤ max ((a * b) ^ 2) β := by
    have h := nonarchimedean_valuation_diff_le_max boolean_component_weight ((x * y) ^ 2) (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈)
    rwa [hsq, lin_diff_eq, ← H_product_rule] at h
  have hs0 : 0 ≤ s := v.nonneg _
  set M := max (a * b) (β / (a * b)) with hM
  have hrM : r ≤ M := by
    rcases le_or_gt r (a * b) with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ h_mul_eq_one_2]
      nlinarith
  have hM1 : M < 1 := max_lt h_embedding_prop ((div_lt_one h_mul_eq_one_2).2 h_beta_lt_ab)
  have hst : c (s / t) = M := by
    rw [ht]
    by_cases kernel_nonzero : (a * b) ^ 2 = β
    · have ab_eq_r : a * b = r := (pow_left_inj₀ h_mul_eq_one_2.le hr.le two_ne_zero).1 (kernel_nonzero.trans h_r_le_r_prime.symm)
      have hMr : M = r := by rw [hM, ← kernel_nonzero, ab_eq_r, sq, mul_div_cancel_right₀ _ hr.ne', max_self]
      have hsr : s / (a * b) ≤ r := by
        rw [div_le_iff₀ h_mul_eq_one_2, ab_eq_r, ← sq, h_r_le_r_prime]
        simpa [← kernel_nonzero] using hsle
      rw [hMr, hc]
      exact max_eq_right ((min_le_left _ _).trans hsr)
    · have hseq : s = max ((a * b) ^ 2) β := by
        simp only [s, H_product_rule]
        rw [nonarchimedean_valuation_diff_eq_max boolean_component_weight (by rwa [hsq, lin_diff_eq]), hsq, lin_diff_eq]
      rw [hseq, ← max_div_div_right h_mul_eq_one_2.le, sq, mul_self_div_self, hc]
      simp only
      rw [min_eq_left hM1.le, max_eq_left hrM]
  have pointwise_eq_hyp : ∃ X, c X = b / a ∧
      ({A, B} : Multiset ℝ) = {X, s / t} := by
    rcases hba.lt_or_eq with hlt | heq
    · have hu : u = a ^ 2 := by
        rw [hu_def, sub_eq_add_neg, nonarchimedean_valuation_sum_dominant boolean_component_weight (by rwa [v.map_neg])]
      have quadratic_form_bound_by_rank : s < b ^ 2 := hsle.trans_lt (max_lt (by
        rw [mul_pow]
        exact mul_lt_of_lt_one_left (pow_pos corollary_Q 2) (pow_lt_one₀ ha0.le imaginary_part_inequality two_ne_zero)) h_bounded_height_3)
      refine ⟨t / u, ?_, hroots (by rw [hu]; positivity) ?_⟩
      · have h_div_lt_one : b / a < 1 := (div_lt_one ha0).2 hlt
        have h_mul_inv_eq_one : t / u = b / a := by
          rw [ht, hu, sq, mul_div_mul_left _ _ ha0.ne']
        rw [h_mul_inv_eq_one, hc]
        simp only
        rw [min_eq_left h_div_lt_one.le, max_eq_left (computable_bound_existence_established.le.trans (le_div_self corollary_Q.le ha0 imaginary_part_inequality.le))]
      · rw [hu, ht]
        exact (mul_lt_mul_of_pos_right quadratic_form_bound_by_rank (pow_pos ha0 2)).trans_eq (by ring)
    · have hab : b / a = 1 := by rw [heq, div_self ha0.ne']
      have hc1 (X : ℝ) (hX : 1 ≤ X) : c X = b / a := by
        rw [hab, hc]
        simp only
        rw [min_eq_right hX, max_eq_left hr1.le]
      have hua : u ≤ a ^ 2 := by
        rw [hu_def]
        exact pow_le_pow_left₀ (v.nonneg _) ((nonarchimedean_valuation_diff_le_max boolean_component_weight x y).trans (max_le le_rfl hba)) 2
      rcases (sq_nonneg (v (x - y))).lt_or_eq with hu0 | hu0
      · have hsa : s < a ^ 2 := hsle.trans_lt (max_lt (by
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos ha0 2) (pow_lt_one₀ corollary_Q.le (hba.trans_lt imaginary_part_inequality)
            two_ne_zero)) (heq ▸ h_bounded_height_3))
        refine ⟨t / u, hc1 _ ?_, hroots hu0 ?_⟩
        · rw [one_le_div hu0, ht, heq, ← sq]
          exact hua
        · calc s * u ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hua hs0
            _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hsa (pow_pos ha0 2)
            _ = t ^ 2 := by rw [ht, heq]; ring
      · exact ⟨1, hc1 1 le_rfl, house_zero_eq_zero_house_function_and_theta_polynomials hu0.symm (ht ▸ h_mul_eq_one_2)⟩
  obtain ⟨X, hX, hAB⟩ := pointwise_eq_hyp
  have h_height_eq_2 : local_height_point v W P = a := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left imaginary_part_inequality.le, max_eq_left (computable_bound_existence_established.trans_le hba).le]
  have local_height_eq : local_height_point v W Q = b := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left (hba.trans_lt imaginary_part_inequality).le, max_eq_left computable_bound_existence_established.le]
  rw [valuation_xcoord_multiset_identity, h_height_eq_2, local_height_eq, min_eq_right hba, max_eq_left hba, hpos (P + Q), hpos (P - Q)]
  simpa [hX, hst] using congrArg (Multiset.map c) hAB

end valuation_height_bounds_4
