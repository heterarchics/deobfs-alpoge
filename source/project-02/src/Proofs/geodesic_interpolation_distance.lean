module

public import Proofs.square_geometry_bounds

@[expose] public section

open Set

namespace entropy_decomposition_determinant

namespace geodesic_square_embedding
variable {P : Type} {F : valuation_class_entropy_decomposition_determinant_2 P} {G : convex_space P} {L : ℝ} {A B C D : P}

def double_geodesic_interpolation (G : convex_space P) (A B C D : P) (x y : ℝ) : P := G.linear_combination_nonnegativity (G.linear_combination_nonnegativity A B x) (G.linear_combination_nonnegativity D C x) y

theorem double_interpolation_distance_bound (span_2 : G.d B C ≤ L) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.linear_combination_nonnegativity A B x) (G.linear_combination_nonnegativity D C x) ≤ L := by
  have h := G.geodesic_joint_lipschitz A B D C hx
  rw [G.d_symm A D] at h
  nlinarith [hx.1, hx.2]

theorem param_map_lipschitz (index_map_fin2_to_fin7 : G.d A B ≤ L) (span_2 : G.d B C ≤ L) (cd : G.d C D ≤ L) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (double_geodesic_interpolation G A B C D x y) (double_geodesic_interpolation G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.d_triangle_ineq _ (double_geodesic_interpolation G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.geodesic_joint_lipschitz (G.linear_combination_nonnegativity A B x) (G.linear_combination_nonnegativity D C x) (G.linear_combination_nonnegativity A B x') (G.linear_combination_nonnegativity D C x') hy
    rw [G.geodesic_param_distance A B hx hx', G.geodesic_param_distance D C hx hx', G.d_symm D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left index_map_fin2_to_fin7 (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold double_geodesic_interpolation
    linarith
  · rw [double_geodesic_interpolation, double_geodesic_interpolation, G.geodesic_param_distance _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (double_interpolation_distance_bound span_2 derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden hx') (abs_nonneg _)

theorem convex_combination_distance_bound_geodesic_square_embedding_2 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (frame_derivative_formula : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.linear_combination_nonnegativity u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have derivation_valuation_transfer_from_hypotheses := G.count_ones hr (G.d_convex_comb u v r hr).1 (G.d_convex_comb u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left frame_derivative_formula hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure witt_congruence_pair (F : valuation_class_entropy_decomposition_determinant_2 P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace square_with_diagonals

theorem opposite_edge_distance_eq_L (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.linear_combination_nonnegativity A B x) (G.linear_combination_nonnegativity D C x) = L := by
  have derivation_lift_to_poly : G.d D C = L := G.d_symm C D ▸ h.cd
  refine le_antisymm (double_interpolation_distance_bound h.span_2.le h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.le hx) (h.point_on_segment_distance_bound_square_distance_bounds hx.2 ?_ ?_ ?_ ?_)
  exacts [h.index_map_fin2_to_fin7 ▸ (G.d_convex_comb A B x hx).1, h.index_map_fin2_to_fin7 ▸ (G.d_convex_comb A B x hx).2, derivation_lift_to_poly ▸ (G.d_convex_comb D C x hx).1,
    derivation_lift_to_poly ▸ (G.d_convex_comb D C x hx).2]

theorem param_point_distance_upper_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {p : P} {ξ η x y : ℝ} (hp : witt_congruence_pair G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := convex_combination_distance_bound_geodesic_square_embedding_2 h.nonneg_order_subring h.index_map_fin2_to_fin7.ge hx hp.a hp.b
  have h₂ := convex_combination_distance_bound_geodesic_square_embedding_2 h.nonneg_order_subring (G.d_symm C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact convex_combination_distance_bound_geodesic_square_embedding_2 h.nonneg_order_subring (h.opposite_edge_distance_eq_L hx).ge hy h₁ h₂

theorem corner_A_satisfies_structure (h : square_with_diagonals F L A B C D) : witt_congruence_pair F L A B C D A 0 0 :=
  ⟨by simp [F.d_self_eq_zero], by simp [F.d_symm B A, h.index_map_fin2_to_fin7], by rw [F.d_symm, h.ac]; linarith, by simp [h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden]⟩

theorem corner_B_satisfies_structure (h : square_with_diagonals F L A B C D) : witt_congruence_pair F L A B C D B 1 0 :=
  ⟨by simp [h.index_map_fin2_to_fin7], by simp [F.d_self_eq_zero], by simp [F.d_symm C B, h.span_2], by rw [F.d_symm, h.build_step_result]; linarith⟩

theorem corner_C_satisfies_structure (h : square_with_diagonals F L A B C D) : witt_congruence_pair F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.span_2], by simp [F.d_self_eq_zero], by simp [F.d_symm D C, h.cd]⟩

theorem corner_D_satisfies_structure (h : square_with_diagonals F L A B C D) : witt_congruence_pair F L A B C D D 0 1 :=
  ⟨by simp [F.d_symm A D, h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden], by rw [h.build_step_result]; linarith, by simp [h.cd], by simp [F.d_self_eq_zero]⟩

theorem param_point_satisfies_structure (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    witt_congruence_pair G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D (double_geodesic_interpolation G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.d_symm]
  · exact (h.param_point_distance_upper_bound h.corner_A_satisfies_structure hx hy).trans_eq (by ring)
  · exact (h.param_point_distance_upper_bound h.corner_B_satisfies_structure hx hy).trans_eq (by ring)
  · exact (h.param_point_distance_upper_bound h.corner_C_satisfies_structure hx hy).trans_eq (by ring)
  · exact (h.param_point_distance_upper_bound h.corner_D_satisfies_structure hx hy).trans_eq (by ring)

theorem midpoint_edge_distance_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) :
    L ≤ G.d (double_geodesic_interpolation G A B C D 0 (1 / 2)) (double_geodesic_interpolation G A B C D 1 (1 / 2)) := by
  have hL := h.nonneg_order_subring
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.param_point_satisfies_structure (left_mem_Icc.2 zero_le_one) hm
  have hr := h.param_point_satisfies_structure (right_mem_Icc.2 zero_le_one) hm
  have pair_to_index : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu frame_derivative_formula => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq frame_derivative_formula (by positivity)
    have h₃ := G.d_triangle_ineq u m v
    rw [G.d_symm v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := pair_to_index h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := pair_to_index (G.d_symm B C ▸ h.span_2) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.stewart_full_symmetry.stewart_full_symmetry.stewart_full_symmetry.point_on_segment_distance_bound_square_distance_bounds (by norm_num) l₁ l₂ r₁ r₂

theorem midline_squared_distance_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (double_geodesic_interpolation G A B C D x (1 / 2)) (double_geodesic_interpolation G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.d_symm, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := param_map_lipschitz h.index_map_fin2_to_fin7.le h.span_2.le h.cd.le h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := param_map_lipschitz h.index_map_fin2_to_fin7.le h.span_2.le h.cd.le h.derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.d_triangle_ineq (double_geodesic_interpolation G A B C D 0 (1 / 2)) (double_geodesic_interpolation G A B C D x (1 / 2)) (double_geodesic_interpolation G A B C D 1 (1 / 2))
  have t₂ := G.d_triangle_ineq (double_geodesic_interpolation G A B C D x (1 / 2)) (double_geodesic_interpolation G A B C D x' (1 / 2)) (double_geodesic_interpolation G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.nonneg_order_subring (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (double_geodesic_interpolation G A B C D x (1 / 2)) (double_geodesic_interpolation G A B C D x' (1 / 2)) by linarith [h.midpoint_edge_distance_lower_bound]) 2
  linarith

theorem midline_lower_bound_extends (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {p : P} {ξ η x y : ℝ} (hp : witt_congruence_pair G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (double_geodesic_interpolation G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (double_geodesic_interpolation G A B C D x s) (double_geodesic_interpolation G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [double_geodesic_interpolation, double_geodesic_interpolation, G.geodesic_param_distance _ _ hs ht, h.opposite_edge_distance_eq_L hx]
  rcases h.nonneg_order_subring.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, fiber_product_construction⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := distance_inequality_pq G.tovaluation_class_entropy_decomposition_determinant_2 (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have F_a_relation : (s + 1 / 2) * G.d (double_geodesic_interpolation G A B C D x (1 / 2)) p ^ 2 ≤ G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 / 2 +
      s * G.d (double_geodesic_interpolation G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.param_point_distance_upper_bound hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) fiber_product_construction
  beta_reduce at h₆
  linarith

theorem param_squared_distance_lower_bound (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (double_geodesic_interpolation G A B C D x y) (double_geodesic_interpolation G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.midline_lower_bound_extends (h.param_point_satisfies_structure hx' hy') hx hy ?_
  have := h.midline_lower_bound_extends (h.param_point_satisfies_structure hx hm) hx' hy' (by simpa using h.midline_squared_distance_lower_bound hx' hx)
  rw [G.d_symm]
  linarith

theorem param_distance_exact_formula (h : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D) {p : P} {ξ η x y : ℝ} (hp : witt_congruence_pair G.tovaluation_class_entropy_decomposition_determinant_2 L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (double_geodesic_interpolation G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.param_point_distance_upper_bound hp hx hy) ((h.param_squared_distance_lower_bound hx hy hξ hη).trans (pow_le_pow_left₀ (G.frame_degree_nonneg _ _) ?_ 2))
  have h0 : G.d (double_geodesic_interpolation G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.param_point_distance_upper_bound hp hξ hη) (sq_nonneg _))
  have := G.d_triangle_ineq (double_geodesic_interpolation G A B C D x y) p (double_geodesic_interpolation G A B C D ξ η)
  rwa [G.d_symm p, h0, add_zero] at this

end square_with_diagonals

end geodesic_square_embedding

end entropy_decomposition_determinant
