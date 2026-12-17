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
theorem norm_equality_implies_point_equality {u w : X} (h : norm_from_origin u ^ 2 ≤ norm_from_origin w ^ 2) (h' : norm_from_origin w ^ 2 ≤ inner_product_form u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), dist_sq_expansion_normed_cone_structure u w])

theorem midpoint_norm_equality {x y : X} {r : ℝ} (hx : norm_from_origin x ^ 2 ≤ r) (hy : norm_from_origin y ^ 2 ≤ r)
    (h : r ≤ norm_from_origin (katet_metric_space.mid x y) ^ 2) : x = y := by
  have cn := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y 0
  simp only [dist_comm (0 : X), norm_from_origin] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem midpoint_norm_upper_bound {x y : X} {r : ℝ} (hx : norm_from_origin x ^ 2 ≤ r) (hy : norm_from_origin y ^ 2 ≤ r) :
    norm_from_origin (katet_metric_space.mid x y) ^ 2 ≤ r := by
  have cn := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [norm_from_origin] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem inner_product_midpoint_lower_bound {z x y : X} {r : ℝ} (hx : r ≤ inner_product_form z x) (hy : r ≤ inner_product_form z y) :
    r ≤ inner_product_form z (katet_metric_space.mid x y) := by
  have := bregman_is_convex_function z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [katet_metric_space.mid]
  linarith

theorem perturbation_inner_product_bound {t u y : X} {δ : ℝ} (h : norm_from_origin t ^ 2 ≤ inner_product_form t u) (Z_satisfies_relation : dist t y ≤ δ) :
    norm_from_origin y ^ 2 - 3 * norm_from_origin u * δ - δ ^ 2 ≤ inner_product_form u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans Z_satisfies_relation
  have unit_type_decidable : norm_from_origin t ≤ norm_from_origin u := by
    nlinarith [abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 t u), norm_nonneg_normed_cone_structure_3 t, norm_nonneg_normed_cone_structure_3 u]
  have hy : norm_from_origin y ≤ norm_from_origin t + δ := by unfold norm_from_origin; linarith [dist_triangle y t 0, dist_comm y t]
  rw [inner_symm_normed_cone_structure] at h
  nlinarith [inner_lipschitz_in_second_arg u t y, mul_le_mul_of_nonneg_left Z_satisfies_relation (norm_nonneg_normed_cone_structure_3 u), norm_nonneg_normed_cone_structure_3 y]

omit [katet_metric_space X] in
theorem approximation_implies_norm_inequality {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * norm_from_origin w' ^ 2 ≤ inner_product_form u w') :
    norm_from_origin w ^ 2 ≤ inner_product_form u w := by
  choose! w' Z_satisfies_relation bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => Z_satisfies_relation t ht.1 ht.2) lin
  have ci : Continuous fun x : X => inner_product_form u x :=
    continuous_inner_product_identities_2.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => norm_from_origin x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section step_function_structure_matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem three_point_interpolation_bound {z : OnePoint K → M.F} (top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z a) (z c)) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p {a, b, c} z s) ≤ norm_from_origin (z b) := by
  set z₀ := Function.update z b 0
  have zero : limit_of_frobenius_twists p {a, b, c} z₀ s = 0 := by
    rw [sum_subset_zero_ext p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v boolean_component_weight hn => by
      obtain rfl : v = b := by simp at boolean_component_weight hn; tauto
      simp [z₀], sum_pair_2 p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact top_relation
  simpa [hab, hac, hbc, z₀, norm_from_origin, hbc.symm, zero] using sum_dist_le_sum_dist p {a, b, c} z z₀ s

theorem three_point_perturbation_bound {z z' : OnePoint K → M.F} {V V' : M.F} (hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V')
    (top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : norm_from_origin (complex_place_gaussian_factor p {a, b, c} z') ≤ norm_from_origin (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := limit_of_frobenius_twists p N z a
  have shift : limit_of_frobenius_twists p N z' a = h ⊞₂ V := by
    have e := sum_add_smul_eq p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine sum_congr_probabilistic_independence_bounds p N z' _ a fun v boolean_component_weight => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
    rcases boolean_component_weight with rfl | rfl | rfl <;> simp [*]
  have sum := sum_seminorm_le_seminorm_sum p N z a V'
  have two_element_finset := additive_pairing V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from top_relation, show inner_product_form V (0 : M.F) = 0 by simp [inner_product_form, norm_from_origin]] at two_element_finset
  simp [N, hab, hac, hbc] at sum
  have prod : inner_product_form h V ≤ inner_product_form (z b) V := by
    linarith [(hV.step_partition_characterization _).1 (hk a (by simp [N])), (hV.step_partition_characterization _).1 (hk b (by simp [N])),
      (hV.step_partition_characterization _).1 (hk c (by simp [N])), inner_symm_normed_cone_structure V (z a),
      inner_symm_normed_cone_structure V (z c), antipodal_inner_product_nonpos hV h]
  rw [circumcenter_eq_via_one_point p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 ?_
  rw [norm_sq_expansion, norm_sq_expansion, inner_symm_normed_cone_structure V (z b)]
  nlinarith [norm_nonneg_normed_cone_structure_3 h, three_point_interpolation_bound p hab hac hbc top_relation a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem interpolation_cauchy_schwarz {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ inner_product_form (r v) (limit_of_frobenius_twists p N z s)) :
    norm_from_origin (complex_place_gaussian_factor p N z) ^ 2 ≤ inner_product_form (complex_place_gaussian_factor p N z) (complex_place_gaussian_factor p N z') := by
  have H := limit_satisfies_property p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have h_inner_nonneg : ∀ v ∈ N, 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (r v)) (complex_place_gaussian_factor p N z) := fun v boolean_component_weight =>
    ge_of_tendsto' (martingale_type_via_monotone_linear_growth.projection_tendsto _ _) fun s => by
      rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, limit_component_identity]; exact pos v boolean_component_weight s
  have step : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension v (z v) (complex_place_gaussian_factor p N z) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension v (z' v) (complex_place_gaussian_factor p N z) := fun v boolean_component_weight => by
    rw [e v boolean_component_weight]; linarith [martingale_type_via_monotone_linear_growth.height_subadditivity_limit (complex_place_gaussian_factor p N z) v (z v) (r v), h_inner_nonneg v boolean_component_weight]
  have deg : martingale_type_via_monotone_linear_growth.divisibility_relation N z (complex_place_gaussian_factor p N z) ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N z' (complex_place_gaussian_factor p N z) := by
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (limit_satisfies_property p N z').le _ H.fin]

end step_function_structure_matrix_step_filtration_foundations

section indexing_map_density_and_fiber_bounds
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (a b c : M.F)

theorem zero_ne_one_in_algebraic_closure : ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ≠ ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem moeb_at_zero : three_branch_moment_function a b c ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = a := by
  simp [three_branch_moment_function]

theorem moeb_at_one : three_branch_moment_function a b c ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = b := by
  simp [three_branch_moment_function]

theorem moeb_at_infinity : three_branch_moment_function a b c OnePoint.infty = c := by
  simp [three_branch_moment_function]

variable {a b c}
theorem interpolation_preserves_property_measure_interpolation_bounds {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    P (three_branch_moment_function a b c v) := by
  unfold three_branch_moment_function; split_ifs <;> assumption

theorem interpolation_additive (a' b' c' : M.F) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    three_branch_moment_function (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = three_branch_moment_function a b c v ⊞₂ three_branch_moment_function a' b' c' v := by
  unfold three_branch_moment_function; split_ifs <;> rfl

variable {V V' : M.F} (hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V') (bounding_sequence : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V' a) (index_degree : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V' b)
  (unit_ball_embedding : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V' c)
include hV bounding_sequence index_degree unit_ball_embedding

theorem interpolation_bound_ac_le (top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a c) :
    norm_from_origin (complex_place_gaussian_factor p (three_point_finset p) (three_branch_moment_function a b (c ⊞₂ V))) ≤ norm_from_origin (V ⊞₂ b) := by
  classical
  have := three_point_perturbation_bound p zero_ne_one_in_algebraic_closure (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := three_branch_moment_function a b c) (z' := three_branch_moment_function a b (c ⊞₂ V)) hV (by rwa [moeb_at_zero, moeb_at_infinity])
    (fun v _ => interpolation_preserves_property_measure_interpolation_bounds bounding_sequence index_degree unit_ball_embedding v) (by simp [three_branch_moment_function]) (by simp [three_branch_moment_function]) (by simp [three_branch_moment_function])
  rw [moeb_at_one] at this
  convert this using 4
  unfold three_point_finset; rfl

theorem interpolation_bound_bc_le (top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b c) :
    norm_from_origin (complex_place_gaussian_factor p (three_point_finset p) (three_branch_moment_function a b (c ⊞₂ V))) ≤ norm_from_origin (V ⊞₂ a) := by
  classical
  have := three_point_perturbation_bound p zero_ne_one_in_algebraic_closure.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := three_branch_moment_function a b c) (z' := three_branch_moment_function a b (c ⊞₂ V)) hV (by rwa [moeb_at_one, moeb_at_infinity])
    (fun v _ => interpolation_preserves_property_measure_interpolation_bounds bounding_sequence index_degree unit_ball_embedding v) (by simp [three_branch_moment_function]) (by simp [three_branch_moment_function]) (by simp [three_branch_moment_function])
  rw [moeb_at_zero, Finset.insert_comm] at this
  convert this using 4
  unfold three_point_finset; rfl

end indexing_map_density_and_fiber_bounds

theorem interpolation_preserves_vanishing {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} {Z : product_finite_type → Γ}
    {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} {z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F} (hz : ∀ v ∈ N, stabilizer_of_coloring Z (z v))
    (s) : stabilizer_of_coloring Z (limit_of_frobenius_twists p N z s) := fun g hg =>
  (commorphism_preserves_weighted_sum p N z s (W.act.hom g) (W.log_bound_invariant g Unit)).symm.trans
    (sum_congr_probabilistic_independence_bounds p N _ _ s fun v boolean_component_weight => hz v boolean_component_weight g hg)

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
