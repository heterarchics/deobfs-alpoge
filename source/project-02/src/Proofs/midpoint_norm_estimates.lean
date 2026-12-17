module
public import Proofs.submodule_index_structure

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds matrix_step_filtration_foundations

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

omit [katet_metric_space X] in
theorem norm_eq_of_sandwich {u w : X} (h : norm_from_origin u ^ 2 ≤ norm_from_origin w ^ 2) (h' : norm_from_origin w ^ 2 ≤ inner_product_form u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_formula_geodesic_square_embedding u w]) (sq_nonneg _)))

theorem midpoint_eq_of_norm_bound {x y : X} {r : ℝ} (hx : norm_from_origin x ^ 2 ≤ r) (hy : norm_from_origin y ^ 2 ≤ r) (h : r ≤ norm_from_origin (katet_metric_space.mid x y) ^ 2) :
    x = y := by
  have cn := katet_metric_space.midpoint_distance_inequality_convex_geometry_busemann x y 0
  simp only [dist_comm (0 : X)] at cn
  change norm_from_origin _ ^ 2 ≤ (norm_from_origin x ^ 2 + norm_from_origin y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem midpoint_norm_bound_measure_interpolation_bounds {x y : X} {r : ℝ} (hx : norm_from_origin x ^ 2 ≤ r) (hy : norm_from_origin y ^ 2 ≤ r) :
    norm_from_origin (katet_metric_space.mid x y) ^ 2 ≤ r := by
  have cn := katet_metric_space.midpoint_distance_inequality_convex_geometry_busemann x y 0
  simp only [dist_comm (0 : X)] at cn
  change norm_from_origin _ ^ 2 ≤ (norm_from_origin x ^ 2 + norm_from_origin y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem midpoint_inner_product_bound {z x y : X} {r : ℝ} (hx : r ≤ inner_product_form z x) (hy : r ≤ inner_product_form z y) : r ≤ inner_product_form z (katet_metric_space.mid x y) := by
  rw [mid_eq_half_smul_midpoint, bregman_smul_right]
  push_cast
  linarith [inner_add_le_right z x y]

theorem approximate_inner_product_lower_bound {t u y : X} {δ : ℝ} (h : norm_from_origin t ^ 2 ≤ inner_product_form t u) (of_target : dist t y ≤ δ) :
    norm_from_origin y ^ 2 - 3 * norm_from_origin u * δ - δ ^ 2 ≤ inner_product_form u y := by
  have t0 := norm_nonneg_normed_cone_structure_2 t
  have u0 := norm_nonneg_normed_cone_structure_2 u
  have δ0 : 0 ≤ δ := dist_nonneg.trans of_target
  have short : norm_from_origin t ≤ norm_from_origin u := by
    have := h.trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have triangular_map : norm_from_origin y ≤ norm_from_origin t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl of_target)
  have sq := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 y) triangular_map 2
  have realized_L_lipschitz := (bregman_one_sided_lipschitz u t y).trans (mul_le_mul_of_nonneg_left of_target u0)
  rw [dist_symm_normed_cone_structure u t] at realized_L_lipschitz
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [katet_metric_space X] in
theorem limit_approximation_inequality {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * norm_from_origin w' ^ 2 ≤ inner_product_form u w') :
    norm_from_origin w ^ 2 ≤ inner_product_form u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' of_target le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) of_target zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((inner_continuous_normed_cone_structure_2.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section step_function_structure_matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem barycenter_norm_bound {z : OnePoint K → M.F} (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z a) (z c)) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p {a, b, c} z s) ≤ norm_from_origin (z b) := by
  have zero : limit_of_frobenius_twists p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [extend_finset_zero p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), agg_pair_eq_binary_op p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, H_dominates_image]
    intro v frame_derivative_formula hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using frame_derivative_formula
    exact Function.update_self ..
  have realized_L_lipschitz := dist_agg_le_sum_dist p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at realized_L_lipschitz
  exact realized_L_lipschitz

theorem pairwise_separated_sum_bound {z z' : OnePoint K → M.F} {V V' : M.F} (hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V') (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : norm_from_origin (limit_under_at_top_construction p {a, b, c} z') ≤ norm_from_origin (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : limit_of_frobenius_twists p {a, b, c} z' a = limit_of_frobenius_twists p {a, b, c} z a ⊞₂ V := by
    have := shift_linearity_of_construction p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v frame_derivative_formula => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at frame_derivative_formula
    rcases frame_derivative_formula with rfl | rfl | rfl <;> simp [*]
  have up := hV.mirror_inner_product_nonpos (limit_of_frobenius_twists p {a, b, c} z a)
  have pos := sum_eval_le_agg_eval p {a, b, c} z a V'
  have scaled_la_minus_delta := (hV.step_decomposition_iff _).1 (hk a (by simp))
  have index_degree := (hV.step_decomposition_iff _).1 (hk b (by simp))
  have unit_ball_embedding := (hV.step_decomposition_iff _).1 (hk c (by simp))
  have two_element_finset := H_dominates_image.mirror_inner_product_nonpos V
  have short := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (barycenter_norm_bound p hab hac hbc H_dominates_image a) 2
  rw [sum] at pos
  rw [dist_symm_normed_cone_structure V, dist_symm_normed_cone_structure V] at two_element_finset
  refine (sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 ?_
  rw [invariant_under_point p _ _ a, keep, norm_add_sq_x, norm_add_sq_x, dist_symm_normed_cone_structure V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem barycenter_perturbation_inequality {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ inner_product_form (r v) (limit_of_frobenius_twists p N z s)) : norm_from_origin (limit_under_at_top_construction p N z) ^ 2 ≤ inner_product_form (limit_under_at_top_construction p N z) (limit_under_at_top_construction p N z') := by
  have H := satisfies_admissibility p N z
  refine H.eq.ge.trans (le_trans ?_ ((satisfies_admissibility p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v frame_derivative_formula => ?_) _
  have epsilon_index : 0 ≤ inner_product_form (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (r v)) (limit_under_at_top_construction p N z) :=
    ge_of_tendsto' (transcendental_extension_transcendental_valuation_approximation_2.tendsto_map_cofinite _ _) fun s => by rw [transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, eval_at_point_probabilistic_independence_bounds]; exact pos v frame_derivative_formula s
  rw [e v frame_derivative_formula]
  linarith [transcendental_extension_transcendental_valuation_approximation_2.additive_inequality (limit_under_at_top_construction p N z) v (z v) (r v)]
end step_function_structure_matrix_step_filtration_foundations

section indexing_map_density_and_fiber_bounds
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (a b c : M.F)

theorem zero_ne_one_in_one_point : ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ≠ ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem ternary_at_zero : one_point_case_split_module_map_teichmuller a b c ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = a := ite_eq_left rfl
theorem ternary_at_one : one_point_case_split_module_map_teichmuller a b c ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = b := by
  rw [one_point_case_split_module_map_teichmuller, ite_eq_right zero_ne_one_in_one_point.symm, ite_eq_left rfl]
theorem ternary_at_infinity : one_point_case_split_module_map_teichmuller a b c OnePoint.infty = c := by
  rw [one_point_case_split_module_map_teichmuller, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem triple_map_preserves_property_measure_interpolation_bounds {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : P (one_point_case_split_module_map_teichmuller a b c v) := by
  unfold one_point_case_split_module_map_teichmuller
  split_ifs <;> assumption
theorem triple_map_additive (a' b' c' : M.F) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    one_point_case_split_module_map_teichmuller (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = one_point_case_split_module_map_teichmuller a b c v ⊞₂ one_point_case_split_module_map_teichmuller a' b' c' v := by
  unfold one_point_case_split_module_map_teichmuller
  split_ifs <;> rfl

variable {V V' : M.F} (hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V') (scaled_la_minus_delta : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element V V' a) (index_degree : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element V V' b) (unit_ball_embedding : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element V V' c)
include hV scaled_la_minus_delta index_degree unit_ball_embedding
theorem valuation_bound_via_c_comparison (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a c) : norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b (c ⊞₂ V))) ≤ norm_from_origin (V ⊞₂ b) := by
  classical
  have := pairwise_separated_sum_bound p zero_ne_one_in_one_point (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := one_point_case_split_module_map_teichmuller a b c)
    (z' := one_point_case_split_module_map_teichmuller a b (c ⊞₂ V)) hV (by rwa [ternary_at_zero, ternary_at_infinity]) (fun v _ => triple_map_preserves_property_measure_interpolation_bounds scaled_la_minus_delta index_degree unit_ball_embedding v)
    (by rw [ternary_at_zero, ternary_at_zero]) (by rw [ternary_at_one, ternary_at_one]) (by rw [ternary_at_infinity, ternary_at_infinity])
  rw [ternary_at_one] at this
  convert this
  ext v
  simp [three_point_finset]
theorem valuation_bound_via_b_comparison (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b c) : norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b (c ⊞₂ V))) ≤ norm_from_origin (V ⊞₂ a) := by
  classical
  have := pairwise_separated_sum_bound p zero_ne_one_in_one_point.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := one_point_case_split_module_map_teichmuller a b c)
    (z' := one_point_case_split_module_map_teichmuller a b (c ⊞₂ V)) hV (by rwa [ternary_at_one, ternary_at_infinity]) (fun v _ => triple_map_preserves_property_measure_interpolation_bounds scaled_la_minus_delta index_degree unit_ball_embedding v)
    (by rw [ternary_at_one, ternary_at_one]) (by rw [ternary_at_zero, ternary_at_zero]) (by rw [ternary_at_infinity, ternary_at_infinity])
  rw [ternary_at_zero] at this
  convert this
  ext v
  simp [three_point_finset, or_left_comm]
end indexing_map_density_and_fiber_bounds

theorem sato_tate_preserves_valuation {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} {Z : product_finite_type → Γ} {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    {z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F} (hz : ∀ v ∈ N, stabilizer_of_fixed_point Z (z v)) (s) : stabilizer_of_fixed_point Z (limit_of_frobenius_twists p N z s) := fun g hg =>
  (agg_commutes_with_hom p _ _ _ (W.act.hom g) (W.log_bound_invariant g Unit)).symm.trans (congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v frame_derivative_formula => hz v frame_derivative_formula g hg)

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
