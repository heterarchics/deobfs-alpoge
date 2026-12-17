module

public import Proofs.geodesic_convexity_differentiability

@[expose] public section

open Set

namespace entropy_decomposition_determinant

namespace geodesic_square_embedding
variable {P : Type}

theorem distance_inequality_pq (F : valuation_class_entropy_decomposition_determinant_2 P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.d_nonneg_cone_color_count _ _
  have hq : 0 ≤ q := h₂ ▸ F.d_nonneg_cone_color_count _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.count_ones (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure square_with_diagonals (F : valuation_class_entropy_decomposition_determinant_2 P) (L : ℝ) (A B C D : P) : Prop where
  index_map_fin2_to_fin7 : F.d A B = L
  span_2 : F.d B C = L
  cd : F.d C D = L
  derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  build_step_result : F.d B D ^ 2 = 2 * L ^ 2

theorem square_from_side_and_diagonal_bounds (F : valuation_class_entropy_decomposition_determinant_2 P) {L : ℝ} {A B C D : P} (index_map_fin2_to_fin7 : F.d A B ≤ L) (span_2 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : square_with_diagonals F L A B C D := by
  have hL : 0 ≤ L := (F.d_nonneg_cone_color_count _ _).trans index_map_fin2_to_fin7
  have hq := F.product_upper_set A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.d_nonneg_cone_color_count _ _) index_map_fin2_to_fin7 2
  have h2 := pow_le_pow_left₀ (F.d_nonneg_cone_color_count _ _) span_2 2
  have h3 := pow_le_pow_left₀ (F.d_nonneg_cone_color_count _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.d_nonneg_cone_color_count _ _) derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.d_nonneg_cone_color_count _ _) index_map_fin2_to_fin7 ?_, side (F.d_nonneg_cone_color_count _ _) span_2 ?_, side (F.d_nonneg_cone_color_count _ _) cd ?_,
    side (F.d_nonneg_cone_color_count _ _) derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace square_with_diagonals
variable {F : valuation_class_entropy_decomposition_determinant_2 P} {G : convex_space P} {L : ℝ} {A B C D : P}

theorem nonneg_s (h : square_with_diagonals F L A B C D) : 0 ≤ L := h.index_map_fin2_to_fin7 ▸ F.d_nonneg_cone_color_count _ _

theorem stewart_full_symmetry (h : square_with_diagonals F L A B C D) : square_with_diagonals F L B C D A :=
  ⟨h.span_2, h.cd, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, h.index_map_fin2_to_fin7, h.build_step_result, F.d_symm A C ▸ h.ac⟩

theorem zero_index_le_bound (h : square_with_diagonals F L A B C D) : square_with_diagonals F L B A D C :=
  ⟨F.d_symm A B ▸ h.index_map_fin2_to_fin7, F.d_symm D A ▸ h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, F.d_symm C D ▸ h.cd, F.d_symm B C ▸ h.span_2, h.build_step_result, h.ac⟩

theorem midpoint_AC_to_B_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) : L ^ 2 / 2 ≤ G.d (G.is_isometric_embedding_convex_comb A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.d_convex_comb A C _ hr
  have hD := G.count_ones hr h₁ h₂ D
  have ht := G.d_triangle_ineq B (G.is_isometric_embedding_convex_comb A C (1 / 2)) D
  rw [G.d_symm A D, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, h.cd, h.ac] at hD
  rw [G.d_symm B (G.is_isometric_embedding_convex_comb A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.d_nonneg_cone_color_count _ _) ht 2
  rw [h.build_step_result] at this
  nlinarith [sq_nonneg (G.d (G.is_isometric_embedding_convex_comb A C (1 / 2)) B - G.d (G.is_isometric_embedding_convex_comb A C (1 / 2)) D)]

theorem interpolation_AC_to_B_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.is_isometric_embedding_convex_comb A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.nonneg_s
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.d_nonneg_cone_color_count _ _
  have he : 0 < G.d A C := by
    refine (G.d_nonneg_cone_color_count _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.is_isometric_embedding_convex_comb A C t) (G.is_isometric_embedding_convex_comb A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.geodesic_param_distance A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := distance_inequality_pq G.tovaluation_class_entropy_decomposition_determinant_2 e₁ (G.d_convex_comb A C _ hr).2 (by rw [(G.d_convex_comb A C t ht).2]; ring) B
  rw [G.d_symm C B, h.span_2] at key
  have hm := mul_le_mul_of_nonneg_left h.midpoint_AC_to_B_bound (show 0 ≤ 1 - t by linarith)
  have F_a_relation : (1 - t) * G.d (G.is_isometric_embedding_convex_comb A C (1 / 2)) B ^ 2 ≤ G.d (G.is_isometric_embedding_convex_comb A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at F_a_relation
  refine le_of_sq_le_sq ?_ (G.d_nonneg_cone_color_count _ _)
  nlinarith [sq_nonneg (t * L)]

theorem point_on_AB_to_C_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.nonneg_s
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have derivation_valuation_transfer_from_hypotheses := G.count_ones ht (G.d_convex_comb A C t ht).1 (G.d_convex_comb A C t ht).2 u
    have pred_trace := G.d_triangle_ineq (G.is_isometric_embedding_convex_comb A C t) u B
    have hB := h.interpolation_AC_to_B_lower_bound h0.le h1
    rw [h₁, h.ac, G.d_symm C u] at derivation_valuation_transfer_from_hypotheses
    have hu : (r - t) * L ≤ G.d (G.is_isometric_embedding_convex_comb A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.is_isometric_embedding_convex_comb A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem point_on_segment_distance_bound_square_distance_bounds (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (sum_problem_instance_parameters : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.zero_index_le_bound.point_on_AB_to_C_lower_bound (u := z) (r := 1 - r) (by linarith) (G.d_symm z B ▸ z₂)
    (by rw [G.d_symm, z₁]; ring)
  have hu := h.stewart_full_symmetry.stewart_full_symmetry.point_on_AB_to_C_lower_bound (u := u) (r := 1 - r) (by linarith) (G.d_symm u C ▸ sum_problem_instance_parameters)
    (by rw [G.d_symm, u₁]; ring)
  have hq := G.product_upper_set A z u D
  rw [z₁, G.d_symm u D, u₁, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, G.d_symm A u] at hq
  refine le_of_sq_le_sq ?_ (G.d_nonneg_cone_color_count _ _)
  nlinarith

end square_with_diagonals

end geodesic_square_embedding

end entropy_decomposition_determinant
