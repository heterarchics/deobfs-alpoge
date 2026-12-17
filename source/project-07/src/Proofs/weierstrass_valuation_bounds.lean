module

public import Proofs.weierstrass_valuation_chord

public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_triangle_inequality_valuation_height_bounds_5 (boolean_component_weight : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using boolean_component_weight x (-y)

private lemma weierstrass_valuation_bounds_2 (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : minimal_model_condition v W) {x y : K} (hx : v x < 1) (hy : v y ≤ √(v W.b₈)) :
    v (weierstrass_chord_product_sq W x y) = v W.b₈ ∧ v (weierstrass_chord_sum_expr W x y) ≤ max (v x * v y) (v W.b₈) := by
  obtain ⟨hb₂, h_4, coefficients_integral, h_fourth_component_5, coeff_integrality⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos coeff_integrality
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : √(v W.b₈) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h_fourth_component_5
  have ha := v.nonneg x
  have hb := v.nonneg y
  have hs1 : v (x + y) < 1 := (boolean_component_weight x y).trans_lt (max_lt hx (hy.trans_lt hr1))
  have hs0 := v.nonneg (x + y)
  have h2 : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using boolean_component_weight 1 1
  have hab : v x * v y < √(v W.b₈) := by nlinarith
  have h_mul_eq_one_2 := mul_nonneg ha hb
  have h_embedding_prop : v x * v y < 1 := hab.trans hr1
  have h_prod_bound : v ((x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y)) < v (-W.b₈) := by
    rw [v.map_neg]
    refine (nonarchimedean_triangle_inequality_valuation_height_bounds_5 boolean_component_weight _ _).trans_lt
      (max_lt ((nonarchimedean_triangle_inequality_valuation_height_bounds_5 boolean_component_weight _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · simp only [map_pow, map_mul]
      nlinarith [mul_self_lt_mul_self h_mul_eq_one_2 hab]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₄]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₆]
  refine ⟨?_, ?_⟩
  · have h := boolean_component_weight.add_eq_right_of_lt (fun z ↦ v.map_neg z) h_prod_bound
    rwa [v.map_neg, ← sub_eq_add_neg] at h
  · rw [weierstrass_chord_sum_expr]
    refine (boolean_component_weight _ _).trans (max_le ((boolean_component_weight _ _).trans (max_le ((boolean_component_weight _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · simp only [map_mul]
      have h2s := mul_le_mul h2 hs1.le hs0 zero_le_one
      exact le_max_of_le_left (by nlinarith [v.nonneg (2 : K)])
    · simp only [map_mul, hb₂, one_mul]
      exact le_max_left _ _
    · simp only [map_mul]
      exact le_max_of_le_right (by nlinarith [v.nonneg W.b₄])
    · exact le_max_of_le_right coefficients_integral

theorem general_implies_small_bounded_identity : general_implies_small_bounded := by
  unfold general_implies_small_bounded valuation_case_small_bounded
  intro h_log_house_bound_4 K _ v W boolean_component_weight hW P Q hP hQ
  obtain ⟨hs, ht⟩ := weierstrass_valuation_bounds_2 boolean_component_weight hW hP hQ
  have hβ : 0 < v W.b₈ := v.pos hW.2.2.2.2
  have one_le_exp_beta : v W.b₈ < 1 := hW.2.2.2.1
  set r := √(v W.b₈) with h_r_def
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ
  have hr : r ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : r < 1 := by rw [h_r_def, Real.sqrt_lt' one_pos]; simpa using one_le_exp_beta
  have kernel_nonzero (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨h_eq, -, -, -, h_one⟩ :=
    h_log_house_bound_4 K v W boolean_component_weight P Q (kernel_nonzero P hP) (kernel_nonzero Q (hQ.trans_lt hr1)) _ _ _ _ _ rfl rfl rfl rfl rfl
  have local_height_eq : local_height_point v W Q = r := by
    rw [local_height_point, min_eq_left (hQ.trans hr1.le)]
    exact max_eq_right hQ
  set a := v (P.xRep 0)
  have hb := v.nonneg (Q.xRep 0)
  rw [valuation_xcoord_multiset_identity, local_height_eq]
  rcases le_or_gt a r with ball_image_subset | ball_image_subset
  · have hu : v (P.xRep 0 - Q.xRep 0) ^ 2 ≤ v W.b₈ := by
      rw [← hr]
      exact pow_le_pow_left₀ (v.nonneg _) ((nonarchimedean_triangle_inequality_valuation_height_bounds_5 boolean_component_weight _ _).trans (max_le ball_image_subset hQ)) 2
    have hab : a * v (Q.xRep 0) ≤ v W.b₈ := by nlinarith [v.nonneg (P.xRep 0)]
    obtain ⟨h1, h2⟩ := h_one (by rw [hs]; exact hβ) (by rw [hs]; exact ht.trans (max_le hab le_rfl))
      (by rw [hs]; exact hu)
    have hpos (R : W.toAffine.Point) (hR : 1 ≤ v (R.xRep 0)) : local_height_point v W R = 1 := by
      rw [local_height_point, min_eq_right hR]
      exact max_eq_left hr1.le
    have h_height_eq_2 : local_height_point v W P = r := by
      rw [local_height_point, min_eq_left hP.le]
      exact max_eq_right ball_image_subset
    have h_r_le_r_prime : r * r = v W.b₈ := by rw [← sq, hr]
    rw [h_height_eq_2, hpos _ h1, hpos _ h2, min_self, max_self, div_self hr0.ne', h_r_le_r_prime,
      div_self hβ.ne', max_eq_right one_le_exp_beta.le]
  · have ha0 : 0 < a := hr0.trans ball_image_subset
    have hdiff : v (P.xRep 0 - Q.xRep 0) = a := by
      rw [sub_eq_add_neg]
      exact boolean_component_weight.add_eq_left_of_lt (fun z ↦ v.map_neg z) (by rw [v.map_neg]; exact hQ.trans_lt ball_image_subset)
    have hra : r / a < 1 := (div_lt_one ha0).2 ball_image_subset
    have hle : a * r ≤ r / a := by
      rw [le_div_iff₀ ha0]
      have h_idempotent_4 : a * a < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right h_idempotent_4 hr0]
    have hsum : v (weierstrass_chord_sum_expr W (P.xRep 0) (Q.xRep 0)) ≤ a * r :=
      ht.trans (max_le (by nlinarith) (by nlinarith))
    have h_ratio_eq : r / a * a ^ 2 = a * r := by
      rw [div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    obtain ⟨h1, h2⟩ := h_eq (r / a) (div_pos hr0 ha0) (by rw [hdiff]; positivity)
      (by rw [hs, hdiff, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne'), hr])
      (by rw [hdiff, h_ratio_eq]; exact hsum)
    have hpos (R : W.toAffine.Point) (hR : v (R.xRep 0) = r / a) : local_height_point v W R = r / a := by
      rw [local_height_point, hR, min_eq_left hra.le]
      exact max_eq_left (le_div_self hr0.le ha0 hP.le)
    have h_height_eq_2 : local_height_point v W P = a := by
      rw [local_height_point, min_eq_left hP.le]
      exact max_eq_left ball_image_subset.le
    have ratio_eq_r_over_a : v W.b₈ / (a * r) = r / a := by
      rw [← hr, div_eq_div_iff (by positivity) ha0.ne']
      ring
    rw [h_height_eq_2, hpos _ h1, hpos _ h2, min_eq_right ball_image_subset.le, max_eq_left ball_image_subset.le, ratio_eq_r_over_a,
      max_eq_right hle]

end valuation_height_bounds_4
