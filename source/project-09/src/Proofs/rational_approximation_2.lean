module

public import Proofs.good_regime_bounds_2
import Proofs.submodule_vanishing_filter

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shift_admissible_point
open normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)

include hA in
theorem base_case_predicate (a : ℕ) : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ 0 a 0 := by
  filter_upwards [eventually_good_regime] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.zero_2 hA).mono (by linarith [hs.t]) (by simp), almost_every_def.ramsey_of_always (hs.w_pos a).le fun p E hE => ?_⟩
  have red : A.res_functorial_map p.1 0 = 0 := norm_eq_zero_iff_normed_cone_structure.1 ((projection_preserves_mean_and_support p.1 0).2.trans norm_zero_normed_cone_structure_2)
  beta_reduce
  rw [red, (𝒮 p).T.S_G_at_zero_is_zero E hE.1, dense_embedding_data.map_preserves_zero_core_morphism_isometry_2, dist_self]
  exact (hs.w_pos a).le

include h₀
theorem gaussian_weighted_cutoff {j a c : ℕ} (h : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c) : ∀ᶠ s : Sc in sc_filter, ∀ 𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s,
    ∃ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), lifted_rational_point_structure d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) := by
  filter_upwards [h, eventually_property_good_regime_eventual_bounds_3 n h₀] with s h h_good_regime 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (h_good_regime (ex n j) 0 (ex_lower_bound_good_regime_eventual_bounds n j)) (int_lift_abs_le_q _)
  obtain ⟨I, hI⟩ := finitely_supported_implies_exists_index hG.fin
  obtain ⟨l, hl⟩ := index_not_in_finite_set (s.S_bound n C₀ (ex n j + 1)) (insert (index_shift_fn (s.S_bound n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := box_existence (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (s.sc_lower_bound_sc_parameter_definitions n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩

theorem eventual_bound_on_complexity : ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → good_element_condition_growth_sequence_moments 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (zmod_to_int_lift (mv_polynomial_var_image (s.S_bound n C₀ k) l)) → norm_from_origin G ≤ 2 := by
  filter_upwards [eventually_exists_edge_labeling n h₀, eventually_gap_bound_good_regime_eventual_bounds_3 n, eventually_positive h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := almost_every_def.almost_every_nonempty lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := triangle_inequality_good_regime_eventual_bounds (A.res_functorial_map p.1 G) ((𝒮 p).map_2 ((𝒮 p).T.G j E))
  rw [(projection_preserves_mean_and_support p.1 G).2, (dense_embedding_data.map_preserves_invariants _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]

include hA
theorem eventual_rational_approximation (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → choice_admissibility s q → choice_admissibility s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, stabilizer_of_fixed_point (shifted_pair B.X B.Y) (cross_block_apply p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (proj_onto_config_range B.X w) ≤ s.sc_inv_lam_pow_c 2 ∧
      norm_from_origin w ≤ 3 * norm_from_origin z + s.lam * s.t / 5 + 20 ∧ almost_every_def (s.sc_inv_lam_pow_c 1) fun p =>
        let e := 3 * dist (A.res_functorial_map p.1 z) ((𝒮 p).map_2 (cross_block_apply p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inverse_log_squared s.lam) B (cross_block_apply p)
        dist (B.g 6 • A.res_functorial_map p.1 w) ((𝒮 p).map_2 (proj_onto_config_range B.Box_g6_eval u)) ≤ e ∧ norm_from_origin (proj_onto_special_set u) ≤ e ∧ norm_from_origin (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := box_approximation_existence_probabilistic_independence_bounds_4 (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [eventually_good_regime, hQ, J_dominates_poly_in_lam 1 c] with s hs hQ left_kernel_of_one_minus_eps 𝒮 q q' B z R cross_block_apply hq hq' sq sq' hz hR fix
  unfold choice_admissibility at sq sq'
  have ht := hs.good_regime_t_positive
  obtain ⟨w, hw, of_target, h_red, red⟩ := hQ 𝒮 B z R _ cross_block_apply hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.q_pow_ge_one k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, of_target.trans (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_2 hk), h_red.trans ?_, red.mono (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_2 (by omega)) fun _ h => h⟩
  · linarith [hs.lam_t_sq_bound, hs.two_pow_q_le_C hk, hs.q_pow_ge_one k]
  · linarith [hs.lam_pow_strict_growth_good_regime_parameter_bounds_2 (show c < c + C₁ + 1 by omega), hs.lam_pow_strict_growth_good_regime_parameter_bounds_2 (show C₁ < c + C₁ + 1 by omega),
      hs.q_pow_ge_one (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.sieve_lambda_positive]

omit hA h₀ in
theorem box_extension_with_bound {p : Nat.Primes} {lam η : ℝ} (S : dense_embedding_data (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : step_function_bounded_support_probabilistic_independence_bounds w R)
    (h_approx_cond_2 : approx_condition_A S.T j δ (transport_point_along_coloring B.Box_g6_eval (proj_onto_config_range B.Box_g6_eval u))) (of_target : dist (B.g 6 • A.res_functorial_map p w) (S.map_2 (proj_onto_config_range B.Box_g6_eval u)) ≤ e) :
    ∃ yo, approx_condition_A S.T j (δ + 4 * e) yo ∧ step_function_bounded_support_probabilistic_independence_bounds (yo B.X) R ∧ dist (A.res_functorial_map p w) (S.map_2 (yo B.X)) ≤ e := by
  have hX := construction_satisfies_property_good_regime_eventual_bounds hq B.box_dim
  have back : loc_rename (B.g 6)⁻¹ B.Box_g6_eval = B.X := action_inv_cancel _ _
  set x := (B.g 6)⁻¹ • proj_onto_config_range B.Box_g6_eval u with hx
  have read : transport_point_along_coloring B.Box_g6_eval (proj_onto_config_range B.Box_g6_eval u) B.X = x := by rw [← back]; exact satisfies_eval_eq_smul (projection_is_fixed_point _ _) _
  have fix : stabilizer_of_fixed_point B.X x := back ▸ (projection_is_fixed_point B.Box_g6_eval u).smul _
  have dist_bound_exact : dist (A.res_functorial_map p w) (S.map_2 x) ≤ e := by
    rwa [hx, S.map_preserves_group_action, ← dist_smul (B.g 6), smul_inv_smul]
  have singleton_lift_bound : dist (A.res_functorial_map p w) (S.map_2 (x.truncate_step R)) ≤ e := by
    rw [S.map_preserves_dilation, ← ((projection_preserves_range_and_boundedness (δ := 0) p).1 hw).scale_by_idempotent]
    exact le_trans (by simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz R).dist_le_mul _ _) dist_bound_exact
  obtain ⟨eqv, equiv_and_proj⟩ := equiv_and_proj_fixed_point hX (y := x.truncate_step R) fun g hg => by rw [group_action_commutes_with_scaling, fix g hg]
  refine ⟨transport_point_along_coloring B.X (x.truncate_step R), (h_approx_cond_2.of_target eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, equiv_and_proj, ← S.map_preserves_distance_core_morphism_isometry_2]
    linarith [dist_triangle_left (S.map_2 x) (S.map_2 (x.truncate_step R)) (A.res_functorial_map p w)]
  · rw [equiv_and_proj]
    exact ball_of_z R x
  · rwa [equiv_and_proj]

theorem multiset_nil (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), lifted_rational_point_structure d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) →
    ∃ y, galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.scaled_lambda a') ∧ norm_from_origin y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := dense_subspace_approximation_existence n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, height_product_bound_height_invariance_and_dependence⟩ := rational_approximation_step_good_regime_eventual_bounds hA h₀ 2
  obtain ⟨C₂, hQ⟩ := eventual_rational_approximation (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [eventually_good_regime, hloc, height_product_bound_height_invariance_and_dependence, hQ, eventually_log_bound n h₀, eventually_exists_edge_labeling n h₀, eventual_bound_on_complexity (A := A) (n := n) h₀,
    J_dominates_poly_in_lam 1 (c + 1), seq1_times_lam_ge_one (a₁ + a' + 2), eventually_lam_one_le 1 (a' + 1)]
    with s hs hloc height_product_bound_height_invariance_and_dependence hQ small hat h_red left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮 j hj B G hG
  set ε := s.scaled_lambda (a₁ + a' + 2)
  have hl := hs.sieve_lambda_positive
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.good_regime_t_squared_bound]
  have l_ne_one : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.sc_lower_bound_sc_parameter_definitions n C₀ (ex n j + 1)
  have rat_smul_apply := hG.rat.smul hA s.lam_cast_eq
  rw [hs.lam_cast_eq, ← pow_succ'] at rat_smul_apply
  obtain ⟨z, hz, h_height_bound_4, h_height_bound⟩ := height_product_bound_height_invariance_and_dependence B.X _ _ _ (construction_satisfies_property_good_regime_eventual_bounds hq _) (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n j)) rat_smul_apply
    (by linarith [hs.lam_t_sq_bound]) (by linarith)
  have h_eventual_bounds := h_red 𝒮 j hj.le _ _ _ G (ex_lower_bound_good_regime_eventual_bounds n j) (by linarith [hs.pos_bounded (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [norm_smul_normed_cone_structure, hs.lam_cast_eq] at h_height_bound_4
  choose cross_block_apply fix of_target sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, h_proj_dist_bound, h_witness_36, cross_block_result⟩ := hQ 𝒮 B z _ cross_block_apply hq (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n j))
    (small _ ((Nat.le_succ _).trans (ex_upper_bound_probabilistic_independence_bounds_2 n j)))
    (hz.mono le_rfl (hs.lam_pow_sum_bound_good_regime_parameter_bounds_2 (by omega) (by omega)))
    (by linarith [hs.lam_t_sq_bound, hs.sigma_tendsto_at_top]) fix
  refine ⟨y, ⟨hy, h_proj_dist_bound, ((h_height_bound.ramsey_and hG.lift).ramsey_and cross_block_result).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.sigma_tendsto_at_top]⟩
  · linarith [hs.succ_bound a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w_pos (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.box_nat (ex_lower_bound_good_regime_eventual_bounds n j) p
  have hz₀ : dist (A.res_functorial_map p.1 z) ((𝒮 p).map_2 (cross_block_apply p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := of_target p E hE
    rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2, add2_comm, dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_nnneg_smul,
      dense_embedding_data.map_commutes_with_locus _ (construction_satisfies_property_good_regime_eventual_bounds hq _).1, dist_comm] at h₁
    have h₂ := shift_isometry (A.res_functorial_map p.1 (s.lam_cast_eq • G)) (s.lam_cast_eq • kernel_quotient_path_construction (A.res p.1) B.X) (s.lam_cast_eq • (𝒮 p).map_2 ((𝒮 p).T.G j E))
      (s.lam_cast_eq • kernel_quotient_path_construction (A.res p.1) B.X)
    rw [dist_self, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.lam_cast_eq, ← adelic_structure.proj_smul_x] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.res_functorial_map p.1 z) (A.res_functorial_map p.1 (s.lam_cast_eq • G) ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction (A.res p.1) B.X)
      (s.lam_cast_eq • (𝒮 p).map_2 ((𝒮 p).T.G j E) ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction (A.res p.1) B.X) ((𝒮 p).map_2 (cross_block_apply p))]
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_2 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_2 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.succ_bound a') hl.le
  have range : step_function_bounded_support_probabilistic_independence_bounds y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h_approx_cond_2, hrange, box_extension_bound⟩ := box_extension_with_bound (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h_approx_cond_2.mono (by linarith), hrange, by linarith⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.shift_admissible_point
