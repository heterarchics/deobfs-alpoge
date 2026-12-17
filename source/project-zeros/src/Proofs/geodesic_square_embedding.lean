module

public import Proofs.square_diagonal_geometry

@[expose] public section

open Set

namespace entropy_decomposition_determinant

namespace geodesic_square_embedding
variable {P : Type} {F : valuation_class_entropy_decomposition_determinant_3 P} {G : convex_space P} {L : ℝ} {A B C D : P}

def double_geodesic_interpolation (G : convex_space P) (A B C D : P) (x y : ℝ) : P := G.convex_comb_preserved (G.convex_comb_preserved A B x) (G.convex_comb_preserved D C x) y

private theorem half_in_unit_interval_geodesic_square_embedding : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem convex_combination_distance_bound_geodesic_square_embedding_3 (quarter_min : G.d B C ≤ L) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved A B x) (G.convex_comb_preserved D C x) ≤ L := by
  have := G.geodesic_lipschitz_both A B D C hx
  rw [G.distance_symmetric_cone_color_count A D] at this
  nlinarith [hx.1, hx.2]

theorem bilinear_map_lipschitz (index_map_fin2_to_fin7 : G.d A B ≤ L) (quarter_min : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (double_geodesic_interpolation G A B C D x y) (double_geodesic_interpolation G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.geodesic_lipschitz_both (G.convex_comb_preserved A B x) (G.convex_comb_preserved D C x) (G.convex_comb_preserved A B x') (G.convex_comb_preserved D C x') hy
  rw [G.geodesic_distance_formula_germ_geodesic_isometry A B hx hx', G.geodesic_distance_formula_germ_geodesic_isometry D C hx hx', G.distance_symmetric_cone_color_count D C] at h1
  have := G.distance_triangle_inequality_entropy_valuation_growth (double_geodesic_interpolation G A B C D x y) (double_geodesic_interpolation G A B C D x' y) (double_geodesic_interpolation G A B C D x' y')
  simp only [double_geodesic_interpolation] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left index_map_fin2_to_fin7 a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (convex_combination_distance_bound_geodesic_square_embedding_3 quarter_min derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden hx') (abs_nonneg (y - y')),
    G.geodesic_distance_formula_germ_geodesic_isometry (G.convex_comb_preserved A B x') (G.convex_comb_preserved D C x') hy hy']

theorem point_on_segment_distance_bound_geodesic_square_embedding {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (boolean_component_weight : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.convex_comb_preserved u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.count_ones hr (G.d_convex_comb u v r hr).1 (G.d_convex_comb u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left boolean_component_weight hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure corner_distance_structure (F : valuation_class_entropy_decomposition_determinant_3 P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem stepped_function_value {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := distance_quadratic_inequality F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace square_with_diagonals

theorem opposite_edge_distance_equals_L (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved A B x) (G.convex_comb_preserved D C x) = L := by
  have h1 := G.d_convex_comb A B x hx
  have h2 := G.d_convex_comb D C x hx
  rw [h.index_map_fin2_to_fin7] at h1
  rw [G.distance_symmetric_cone_color_count D C, h.cd] at h2
  exact le_antisymm (convex_combination_distance_bound_geodesic_square_embedding_3 h.quarter_min.le h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.le hx) (h.cross_segment_distance_lower_bound hx.2 h1.1 h1.2 h2.1 h2.2)

theorem bilinear_point_distance_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : corner_distance_structure G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.s_nonneg
  have e1 := point_on_segment_distance_bound_geodesic_square_embedding hL h.index_map_fin2_to_fin7.ge hx hp.a hp.b
  have e2 := point_on_segment_distance_bound_geodesic_square_embedding hL (by rw [G.distance_symmetric_cone_color_count]; exact h.cd.ge) hx hp.d hp.c
  have eval_rename_sum_inr_eq_aeval_map := point_on_segment_distance_bound_geodesic_square_embedding (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.opposite_edge_distance_equals_L hx).ge hy
    (by linarith) (by linarith)
  unfold double_geodesic_interpolation
  linarith

theorem vertex_A_has_params_zero_zero (h : square_with_diagonals F L A B C D) : corner_distance_structure F L A B C D A 0 0 := by
  constructor <;> simp [F.distance_self_zero_cone_color_count, F.distance_symmetric_cone_color_count B A, F.distance_symmetric_cone_color_count C A, h.index_map_fin2_to_fin7, h.ac, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden] <;> linarith

theorem vertex_B_has_params_one_zero (h : square_with_diagonals F L A B C D) : corner_distance_structure F L A B C D B 1 0 := by
  constructor <;> simp [F.distance_self_zero_cone_color_count, F.distance_symmetric_cone_color_count C B, F.distance_symmetric_cone_color_count D B, h.index_map_fin2_to_fin7, h.quarter_min, h.norm_cone_card_bound] <;> linarith

theorem vertex_C_has_params_one_one (h : square_with_diagonals F L A B C D) : corner_distance_structure F L A B C D C 1 1 := by
  constructor <;> simp [F.distance_self_zero_cone_color_count, F.distance_symmetric_cone_color_count D C, h.ac, h.quarter_min, h.cd] <;> linarith

theorem vertex_D_has_params_zero_one (h : square_with_diagonals F L A B C D) : corner_distance_structure F L A B C D D 0 1 := by
  constructor <;> simp [F.distance_self_zero_cone_color_count, F.distance_symmetric_cone_color_count A D, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, h.norm_cone_card_bound, h.cd] <;> linarith

theorem bilinear_map_self_parameterized (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : corner_distance_structure G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D (double_geodesic_interpolation G A B C D x y) x y :=
  ⟨by rw [G.distance_symmetric_cone_color_count]; linarith [h.bilinear_point_distance_bound h.vertex_A_has_params_zero_zero hx hy],
    by rw [G.distance_symmetric_cone_color_count]; linarith [h.bilinear_point_distance_bound h.vertex_B_has_params_one_zero hx hy],
    by rw [G.distance_symmetric_cone_color_count]; linarith [h.bilinear_point_distance_bound h.vertex_C_has_params_one_one hx hy],
    by rw [G.distance_symmetric_cone_color_count]; linarith [h.bilinear_point_distance_bound h.vertex_D_has_params_zero_one hx hy]⟩

private theorem prod_sum_distrib_equiv {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.d_is_nonneg p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.d_is_nonneg p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.d_is_nonneg q m]
  have := F.distance_triangle_inequality_entropy_valuation_growth p m q
  rw [F.distance_symmetric_cone_color_count m q] at this ⊢
  constructor <;> linarith

theorem midpoint_distance_lower_bound_square_distance_bounds_3 (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) :
    L ≤ G.d (double_geodesic_interpolation G A B C D 0 (1 / 2)) (double_geodesic_interpolation G A B C D 1 (1 / 2)) := by
  have h0 := h.bilinear_map_self_parameterized (x := 0) ⟨le_rfl, zero_le_one⟩ half_in_unit_interval_geodesic_square_embedding
  have h1 := h.bilinear_map_self_parameterized (x := 1) ⟨zero_le_one, le_rfl⟩ half_in_unit_interval_geodesic_square_embedding
  obtain ⟨z₁, z₂⟩ := prod_sum_distrib_equiv (m := double_geodesic_interpolation G A B C D 0 (1 / 2)) h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, sum_problem_instance_parameters⟩ := prod_sum_distrib_equiv (m := double_geodesic_interpolation G A B C D 1 (1 / 2)) ((G.distance_symmetric_cone_color_count C B).trans h.quarter_min)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.relation_swap_all_params.relation_swap_all_params.relation_swap_all_params.cross_segment_distance_lower_bound (by norm_num) z₁ z₂ u₁ sum_problem_instance_parameters

theorem midpoint_distance_squared_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (double_geodesic_interpolation G A B C D x (1 / 2)) (double_geodesic_interpolation G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.distance_symmetric_cone_color_count]
    linarith
  have l1 := bilinear_map_lipschitz h.index_map_fin2_to_fin7.le h.quarter_min.le h.cd.le h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.le ⟨le_rfl, zero_le_one⟩ half_in_unit_interval_geodesic_square_embedding hx
    half_in_unit_interval_geodesic_square_embedding
  have choice_q_H_pi_bound := bilinear_map_lipschitz h.index_map_fin2_to_fin7.le h.quarter_min.le h.cd.le h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.le hx' half_in_unit_interval_geodesic_square_embedding ⟨zero_le_one, le_rfl⟩
    half_in_unit_interval_geodesic_square_embedding
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at choice_q_H_pi_bound
  set S := double_geodesic_interpolation G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.midpoint_distance_lower_bound_square_distance_bounds_3, G.distance_triangle_inequality_entropy_valuation_growth (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.distance_triangle_inequality_entropy_valuation_growth (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.s_nonneg) key 2]

theorem midpoint_to_general_distance_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : corner_distance_structure G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (double_geodesic_interpolation G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 := by
  rcases h.s_nonneg.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (double_geodesic_interpolation G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (double_geodesic_interpolation G A B C D x t) (double_geodesic_interpolation G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [double_geodesic_interpolation, G.geodesic_distance_formula_germ_geodesic_isometry _ _ ht ht', h.opposite_edge_distance_equals_L hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact stepped_function_value (s := 1 / 2 - y) hL (by linarith)
      ((hd hy half_in_unit_interval_geodesic_square_embedding).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd half_in_unit_interval_geodesic_square_embedding h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.bilinear_point_distance_bound hp hx h1)
      (by ring)
  · exact stepped_function_value (s := y - 1 / 2) hL (by linarith)
      ((hd hy half_in_unit_interval_geodesic_square_embedding).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd half_in_unit_interval_geodesic_square_embedding h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.bilinear_point_distance_bound hp hx h0)
      (by ring)

theorem parametrized_distance_squared_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (double_geodesic_interpolation G A B C D x y) (double_geodesic_interpolation G A B C D x' y') ^ 2 := by
  have h1 := h.midpoint_to_general_distance_bound (h.bilinear_map_self_parameterized hx half_in_unit_interval_geodesic_square_embedding) hx' hy'
    (by linarith [h.midpoint_distance_squared_lower_bound hx' hx])
  exact h.midpoint_to_general_distance_bound (h.bilinear_map_self_parameterized hx' hy') hx hy (by rw [G.distance_symmetric_cone_color_count]; linarith)

theorem parametrized_distance_squared_exact (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : corner_distance_structure G.tovaluation_class_entropy_decomposition_determinant_3 L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.bilinear_point_distance_bound hp hx hy) ?_
  have hb : G.d (double_geodesic_interpolation G A B C D ξ η) p = 0 := by
    nlinarith [G.d_is_nonneg (double_geodesic_interpolation G A B C D ξ η) p, h.bilinear_point_distance_bound hp hξ hη]
  have t := G.distance_triangle_inequality_entropy_valuation_growth (double_geodesic_interpolation G A B C D x y) p (double_geodesic_interpolation G A B C D ξ η)
  rw [G.distance_symmetric_cone_color_count p, hb] at t
  linarith [pow_le_pow_left₀ (G.d_is_nonneg _ _) t 2, h.parametrized_distance_squared_lower_bound hx hy hξ hη]

end square_with_diagonals

end geodesic_square_embedding

end entropy_decomposition_determinant
