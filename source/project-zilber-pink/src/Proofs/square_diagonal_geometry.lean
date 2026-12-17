module

public import Proofs.geodesic_convexity_bounds_3

@[expose] public section

open Set

namespace entropy_decomposition_determinant

namespace geodesic_square_embedding
variable {P : Type}

theorem distance_quadratic_inequality (F : valuation_class_entropy_decomposition_determinant_3 P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.d_is_nonneg x c
  have hq := h₂ ▸ F.d_is_nonneg c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.small_nats_distinct_mod_p_private (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure square_with_diagonals (F : valuation_class_entropy_decomposition_determinant_3 P) (L : ℝ) (A B C D : P) : Prop where
  ad_orthogonality : F.d A B = L
  quarter_min : F.d B C = L
  cd : F.d C D = L
  derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  extract_witness_from_existential_bounded_field_degree_framework : F.d B D ^ 2 = 2 * L ^ 2

theorem quadrilateral_diagonal_condition (F : valuation_class_entropy_decomposition_determinant_3 P) {L : ℝ} {A B C D : P} (ad_orthogonality : F.d A B ≤ L) (quarter_min : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    square_with_diagonals F L A B C D := by
  have q := F.product_upper_set A B C D
  have n := F.d_is_nonneg
  have hL := (n A B).trans ad_orthogonality
  have z_sub_x_ne_zero := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at z_sub_x_ne_zero
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s ad_orthogonality; have := s quarter_min; have := s cd; have := s derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at z_sub_x_ne_zero q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t ad_orthogonality (by nlinarith), t quarter_min (by nlinarith), t cd (by nlinarith), t derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities (by nlinarith), ac,
    e ▸ ac⟩

namespace square_with_diagonals
variable {F : valuation_class_entropy_decomposition_determinant_3 P} {G : convex_space P} {L : ℝ} {A B C D : P}

theorem s_nonneg (h : square_with_diagonals F L A B C D) : 0 ≤ L := h.ad_orthogonality ▸ F.d_is_nonneg A B

theorem relation_swap_all_params (h : square_with_diagonals F L A B C D) : square_with_diagonals F L B C D A :=
  ⟨h.quarter_min, h.cd, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, h.ad_orthogonality, h.extract_witness_from_existential_bounded_field_degree_framework, F.distance_symmetric_cone_color_count A C ▸ h.ac⟩

theorem square_swap_symmetry (h : square_with_diagonals F L A B C D) : square_with_diagonals F L B A D C :=
  ⟨F.distance_symmetric_cone_color_count A B ▸ h.ad_orthogonality, F.distance_symmetric_cone_color_count D A ▸ h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, F.distance_symmetric_cone_color_count C D ▸ h.cd, F.distance_symmetric_cone_color_count B C ▸ h.quarter_min, h.extract_witness_from_existential_bounded_field_degree_framework, h.ac⟩

private theorem ad_mul_vec_swap_right : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem midpoint_distance_lower_bound_square_distance_bounds_2 (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) : L ^ 2 / 2 ≤ G.d (G.to_transfer_data A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.d_convex_comb A C _ ad_mul_vec_swap_right
  have k := G.small_nats_distinct_mod_p_private ad_mul_vec_swap_right h₁ h₂ D
  rw [G.distance_symmetric_cone_color_count A D, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.d_is_nonneg _ _) (G.distance_triangle_inequality_entropy_valuation_growth B (G.to_transfer_data A C (1 / 2)) D) 2
  rw [h.extract_witness_from_existential_bounded_field_degree_framework, G.distance_symmetric_cone_color_count B] at t
  nlinarith [sq_nonneg (G.d (G.to_transfer_data A C (1 / 2)) B - G.d (G.to_transfer_data A C (1 / 2)) D)]

theorem interior_point_distance_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.to_transfer_data A C t) B := by
  rcases h.s_nonneg.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.d_is_nonneg _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.d_is_nonneg A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.geodesic_distance_formula_germ_geodesic_isometry A C ht ad_mul_vec_swap_right
  rw [abs_of_nonpos (by linarith)] at e
  have k := distance_quadratic_inequality G.tovaluation_class_entropy_decomposition_determinant_3 e (G.d_convex_comb A C _ ad_mul_vec_swap_right).2 (by rw [(G.d_convex_comb A C t ht).2]; ring) B
  rw [G.distance_symmetric_cone_color_count C B, h.quarter_min] at k
  have k' : (1 - t) * G.d (G.to_transfer_data A C (1 / 2)) B ^ 2 ≤ G.d (G.to_transfer_data A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.midpoint_distance_lower_bound_square_distance_bounds_2 (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.to_transfer_data A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.d_is_nonneg (G.to_transfer_data A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem point_on_AB_distance_to_C (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.s_nonneg
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.d_convex_comb A C t ht
    have c := G.small_nats_distinct_mod_p_private ht e₁ e₂ u
    rw [h₁, h.ac, G.distance_symmetric_cone_color_count C u] at c
    have three_way_shifted_sum := G.distance_triangle_inequality_entropy_valuation_growth (G.to_transfer_data A C t) u B
    rw [h₂] at three_way_shifted_sum
    have w := mul_le_mul_of_nonneg_left (by linarith [h.interior_point_distance_bound t0.le t1] :
      (r - t) * L ≤ G.d (G.to_transfer_data A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.to_transfer_data A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem cross_segment_distance_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (sum_problem_instance_parameters : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.square_swap_symmetry.point_on_AB_distance_to_C (u := z) (r := 1 - r) (by linarith) (by rw [G.distance_symmetric_cone_color_count, z₂])
    (by rw [G.distance_symmetric_cone_color_count, z₁]; ring)
  have c₂ := h.relation_swap_all_params.relation_swap_all_params.point_on_AB_distance_to_C (u := u) (r := 1 - r) (by linarith) (by rw [G.distance_symmetric_cone_color_count, sum_problem_instance_parameters])
    (by rw [G.distance_symmetric_cone_color_count, u₁]; ring)
  have q := G.product_upper_set A z u D
  rw [z₁, G.distance_symmetric_cone_color_count u D, u₁, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, G.distance_symmetric_cone_color_count A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.d_is_nonneg z u, h.s_nonneg]

end square_with_diagonals

end geodesic_square_embedding

end entropy_decomposition_determinant
