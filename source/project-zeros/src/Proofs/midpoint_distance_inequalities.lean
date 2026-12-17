module
public import Proofs.normed_cone_structure

@[expose] public section

open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem midpoint_squared_distance_inequality_additive_combinatorics_sieve (x y z : X) :
    dist z (katet_metric_space.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : katet_metric_space.mid x y = katet_metric_space.convex_comb_preserved x y (1 / 2) := rfl
  rw [e]
  linarith

theorem midpoint_from_x_bound (x y : X) : dist x (katet_metric_space.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := midpoint_squared_distance_inequality_additive_combinatorics_sieve x y x
  rw [dist_self] at h
  linarith

theorem midpoint_from_y_bound (x y : X) : dist y (katet_metric_space.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := midpoint_squared_distance_inequality_additive_combinatorics_sieve x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem cross_distance_inequality_additive_combinatorics_sieve (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := inner_mixed_difference_bound x y a b
  have e1 := dist_sq_expansion_normed_cone_structure x a
  have e2 := dist_sq_expansion_normed_cone_structure y a
  have eval_rename_sum_inr_eq_aeval_map := dist_sq_expansion_normed_cone_structure x b
  have bounded_rational_projection_from_linear_map := dist_sq_expansion_normed_cone_structure y b
  linarith

theorem midpoint_convex_combination_identity (x y : X) : x ⊞₂ y = katet_metric_space.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [midpoint_eq_half_midpoint_sum, ← smul_dist_add, smul_smul]
  norm_num

theorem shifted_midpoint_distance_bound_additive_combinatorics_sieve_2 {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have iterate_99 : norm_from_origin x ^ 2 = norm_from_origin A ^ 2 + r ^ 2 * norm_from_origin F ^ 2 + 2 * r * inner_product_form A F := by
    rw [hx, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; ring
  have ny : norm_from_origin y ^ 2 = norm_from_origin B ^ 2 + r ^ 2 * norm_from_origin F ^ 2 + 2 * r * inner_product_form B F := by
    rw [hy, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; ring
  have sc_J_pow_floor : norm_from_origin S ^ 2 = norm_from_origin A ^ 2 + norm_from_origin B ^ 2 + 2 * inner_product_form A B := by rw [hS, norm_sq_expansion]
  have nu := norm_sq_expansion x y
  have fin_function_fin_equiv_combinatorics : norm_from_origin (S ⊞₂ (2 * r) • F) ^ 2 = norm_from_origin S ^ 2 + 4 * r ^ 2 * norm_from_origin F ^ 2 + 4 * r * inner_product_form S F := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; push_cast; ring
  have duv := dist_sq_expansion_normed_cone_structure (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have h_dist_sq := dist_sq_expansion_normed_cone_structure x y
  have h_nat_degree_mul := dist_sq_expansion_normed_cone_structure A B
  have p1 := additive_pairing (x ⊞₂ y) S ((2 * r) • F)
  rw [inner_smul_right_normed_cone_structure] at p1
  push_cast at p1
  have p2 := additive_pairing S x y
  have two_pow_le_ack_three := additive_pairing S A (r • F)
  rw [inner_smul_right_normed_cone_structure, ← hx] at two_pow_le_ack_three
  have pow_four_le_two_pow := additive_pairing S B (r • F)
  rw [inner_smul_right_normed_cone_structure, ← hy] at pow_four_le_two_pow
  have primrec2_const_second := additive_pairing A A B
  rw [← hS, norm_sq_eq_sq_norm] at primrec2_const_second
  have hecke_Hv_satisfies_condition := additive_pairing B A B
  rw [← hS, norm_sq_eq_sq_norm] at hecke_Hv_satisfies_condition
  have prime_bound_2 := additive_pairing F x y
  rw [inner_symm_normed_cone_structure F (x ⊞₂ y)] at prime_bound_2
  have power_eight_le_two_pow := additive_pairing F A (r • F)
  rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, ← hx, inner_symm_normed_cone_structure F A] at power_eight_le_two_pow
  have lower_bound_9 := additive_pairing F B (r • F)
  rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, ← hy, inner_symm_normed_cone_structure F B] at lower_bound_9
  have hr : (0 : ℝ) ≤ r := r.2
  have h_mono_bound_6 := mul_le_mul_of_nonneg_left (le_trans (add_le_add power_eight_le_two_pow lower_bound_9) prime_bound_2) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := inner_symm_normed_cone_structure (x ⊞₂ y) S
  have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure A S
  have four_element_fin_vector := inner_symm_normed_cone_structure B S
  have linear_bound_coefficient := inner_symm_normed_cone_structure B A
  linarith

theorem scaled_midpoint_expansion (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (inner_product_form (A ⊞₂ B) F - inner_product_form A F - inner_product_form B F) := by
  have d1 := dist_sq_expansion_normed_cone_structure ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := dist_sq_expansion_normed_cone_structure ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := dist_sq_expansion_normed_cone_structure ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have linear_combination_bounded_by_exponential := dist_sq_expansion_normed_cone_structure A B
  have n1 : norm_from_origin ((2 : ℝ≥0) • (r • F)) = 2 * r * norm_from_origin F := by rw [norm_smul_nnreal, norm_smul_nnreal]; push_cast; ring
  have composite_ceil : norm_from_origin ((2 : ℝ≥0) • A) = 2 * norm_from_origin A := by rw [norm_smul_nnreal]; push_cast; ring
  have degree_triple : norm_from_origin ((2 : ℝ≥0) • B) = 2 * norm_from_origin B := by rw [norm_smul_nnreal]; push_cast; ring
  have square_cubic_bound := norm_sq_expansion A B
  have i_two_ge_one : inner_product_form ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * inner_product_form (A ⊞₂ B) F := by
    rw [inner_smul_left_nnreal, inner_smul_left_nnreal, inner_symm_normed_cone_structure F]; push_cast; ring
  have alpha_plus_three_le_two_pow_i_two : inner_product_form ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * inner_product_form A F := by
    rw [smul_invariant_dist, inner_smul_right_normed_cone_structure]; push_cast; ring
  have index_type_d_lower_bound_one : inner_product_form ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * inner_product_form B F := by
    rw [smul_invariant_dist, inner_smul_right_normed_cone_structure]; push_cast; ring
  rw [n1, square_cubic_bound, i_two_ge_one] at d1
  rw [composite_ceil, n1, alpha_plus_three_le_two_pow_i_two] at d2
  rw [degree_triple, n1, index_type_d_lower_bound_one] at d3
  rw [d1, d2, d3]
  linarith

theorem midpoint_foot_distance_bound {a b f x y S : X} (hx : x = katet_metric_space.mid a f) (hy : y = katet_metric_space.mid b f)
    (hS : S = katet_metric_space.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := midpoint_squared_distance_inequality_additive_combinatorics_sieve x y f
  have h2 := midpoint_from_y_bound a f
  rw [← hx] at h2
  have h3 := midpoint_from_y_bound b f
  rw [← hy] at h3
  have h4 := midpoint_squared_distance_inequality_additive_combinatorics_sieve x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := midpoint_squared_distance_inequality_additive_combinatorics_sieve a b x
  rw [← hS] at h5
  have reduction_coordinate_height_dichotomy := midpoint_squared_distance_inequality_additive_combinatorics_sieve a b y
  rw [← hS] at reduction_coordinate_height_dichotomy
  have h7 := midpoint_from_x_bound a f
  rw [← hx, dist_comm a x] at h7
  have z_sub_x_ne_zero := midpoint_from_x_bound b f
  rw [← hy, dist_comm b y] at z_sub_x_ne_zero
  have h_sub_ne_zero := cross_distance_inequality_additive_combinatorics_sieve x y a b
  have eval_sum_result := dist_triangle f (katet_metric_space.mid x y) S
  rw [dist_comm (katet_metric_space.mid x y) S] at eval_sum_result
  have hd_one_one := pow_le_pow_left₀ dist_nonneg eval_sum_result 2
  have h12 := sq_nonneg (dist f (katet_metric_space.mid x y) - dist S (katet_metric_space.mid x y))
  nlinarith

theorem shifted_midpoint_lower_bound {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (inner_product_form (A ⊞₂ B) F - inner_product_form A F - inner_product_form B F) := by
  have key := midpoint_foot_distance_bound (hx.trans (midpoint_convex_combination_identity A (r • F))) (hy.trans (midpoint_convex_combination_identity B (r • F)))
    (midpoint_convex_combination_identity A B)
  have witt_index_identity := scaled_midpoint_expansion A B F r
  have h_mem_sublevel : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [normed_smul_metric_space.dist_smul_nnreal]; push_cast; ring
  rw [h_mem_sublevel] at key
  nlinarith

theorem algebraic_inequality_sqrt_bound {c D t : ℝ} (hD0 : 0 ≤ D) (hdc_2 : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem shifted_midpoint_distance_bound_additive_combinatorics_sieve_3 (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (inner_product_form (A ⊞₂ B) F - inner_product_form A F - inner_product_form B F)) := by
  have h1 := shifted_midpoint_distance_bound_additive_combinatorics_sieve_2 (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := shifted_midpoint_lower_bound (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := op_lipschitz A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (algebraic_inequality_sqrt_bound dist_nonneg hD ?_)
  linarith

end additive_combinatorics_sieve
