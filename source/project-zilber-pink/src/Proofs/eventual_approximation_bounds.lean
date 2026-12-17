module
public import Proofs.good_regime_eventual_bounds_2
import Proofs.submodule_coloring_predicate
public import Proofs.schanuel_growth_parameters
public import Proofs.commutator_defect_bounds
public import Proofs.rational_approximation_regime

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.bounded_height_framework.schanuel_constants_2.base_case_predicate_holds (a : ℕ) : bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ 0 a 0 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.integrable_zero_2 hA).mono (by linarith [hs.t]) (by simp), weight_exception_sum_bound.ramsey_of_always (hs.w_pos a).le fun p E hE => ?_⟩
  have red : A.field_map p.1 0 = 0 := norm_eq_zero_iff_normed_cone_structure.1 ((map_preserves_lattice_configuration_box_element_3 p.1 0).2.trans norm_zero_normed_cone_structure_3)
  beta_reduce
  rw [red, (𝒮 p).T.G_at_zero_vanishes E hE.1, dense_embedding_data.zero_probabilistic_independence_bounds, dist_self]
  exact (hs.w_pos a).le
include h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_exists_b_g {j a c : ℕ} (h : bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ 𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s,
    ∃ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), bounded_height_framework.schanuel_constants_2.structure_rational_lift_with_offset d 𝒮 B G ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) := by
  filter_upwards [h,
    bounded_height_framework.schanuel_constants_2.eventually_satisfies_good_regime_eventual_bounds n h₀] with s h h_good_regime 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (h_good_regime (ex n j) 0 (ex_at_least_one n j)) (zmod_lift_abs_le_q _)
  obtain ⟨I, hI⟩ := exists_finite_support_decomposition hG.fin
  obtain ⟨l, hl⟩ := exists_element_not_in_finset (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (insert (trace_JAJA (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := box_existence_from_inequality (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_complexity_bound
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) → p_adic_norm_formula G ≤ 2 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_exists_E n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_bound_on_G n,
    bounded_height_framework.schanuel_constants_2.eventually_positive h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := weight_exception_sum_bound.dense_nonempty lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := triangle_ineq_x (A.field_map p.1 G) ((𝒮 p).core_morphism_map ((𝒮 p).T.G j E))
  rw [(map_preserves_lattice_configuration_box_element_3 p.1 G).2, (dense_embedding_data.preserves_and_probabilistic_independence_bounds _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_in_box (k c : ℕ) (hk : 2 ≤ k)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_shift_bound_3 : 36 * k + 183 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) (c_bound : c + 1 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → bounded_height_framework.schanuel_constants_2.choice_admissibility s q → bounded_height_framework.schanuel_constants_2.choice_admissibility s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, stabilizer_of_coloring (pair_height_add B.X B.Y) (cross_block_apply p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (preserves_truncation B.X w) ≤ s.sc_inv_lam_pow_c 2 ∧
      p_adic_norm_formula w ≤ 3 * p_adic_norm_formula z + s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) / 5 + 20 ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p =>
        let e := 3 * dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B (cross_block_apply p)
        dist (B.g 6 • A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation B.Box_g6_eval u)) ≤ e ∧ p_adic_norm_formula (proj_onto_set u) ≤ e ∧ p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval u)) ≤ e) := by
  obtain ⟨C₁, normalized_approx, hQ⟩ := bounded_height_framework.schanuel_constants_2.box_approximation_existence_probabilistic_independence_bounds_5 (n := n) hA h₀ k (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    hQ,
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))] with s hs hQ left_kernel_of_one_minus_eps 𝒮 q q' B z R cross_block_apply hq hq' sq sq' hz hR fix
  clear h_shift_bound_3 c_bound normalized_approx
  unfold bounded_height_framework.schanuel_constants_2.choice_admissibility at sq sq'
  have ht := hs.good_state_pos
  obtain ⟨w, hw, Z_satisfies_relation, h_red, red⟩ := hQ 𝒮 B z R _ cross_block_apply hq hq' (by linarith [sq_nonneg (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)]) hz
    (by linarith [hs.q_pow_ge_one k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, Z_satisfies_relation.trans (hs.antitone_good_regime_parameter_bounds_3 hk), h_red.trans ?_, red.mono (hs.antitone_good_regime_parameter_bounds_3 (by omega)) fun _ h => h⟩
  · linarith [hs.lam_t_sq_bound, hs.two_pow_q_leq_C hk, hs.q_pow_ge_one k]
  · linarith [hs.lambda_power_antitone (show c < c + C₁ + 1 by omega), hs.lambda_power_antitone (show C₁ < c + C₁ + 1 by omega),
      hs.q_pow_ge_one (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lam_pos_parameter_bounds_inequalities]
theorem _root_.bounded_height_framework.schanuel_constants_2.one_2 (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : 3 * a' + 9 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), bounded_height_framework.schanuel_constants_2.structure_rational_lift_with_offset d 𝒮 B G ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) →
    ∃ y, bounded_height_framework.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) a') ∧ p_adic_norm_formula y ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * s.lam)) := by
  obtain ⟨a₁, normalized_approx, hloc⟩ := bounded_height_framework.schanuel_constants_2.dense_box_approximation_existence n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨C₁, h_m, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.eventually_rat_approximation_step_good_regime_eventual_bounds_3 hA h₀ 2 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, h_c3, hQ⟩ := bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_in_box (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    hloc,
    height_product_bound_height_invariance_and_dependence,
    hQ,
    bounded_height_framework.schanuel_constants_2.eventually_for_large_C0 n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_exists_E n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_complexity_bound (A := A) (n := n) h₀,
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 (c + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.times_lam_ge_one (a₁ + a' + 2) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 1 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))]
    with s hs hloc height_product_bound_height_invariance_and_dependence hQ small hat h_red left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮 j hj B G hG
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m h_c3
  set ε := (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a₁ + a' + 2)
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have ht := hs.t
  have hlt : 100 * (s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := by nlinarith [hs.good_state_sq_bound]
  have l_ne_one : 100 * s.lam ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by nlinarith
  have hq := s.sc_field_size_at_least_two n C₀ (ex n j + 1)
  have rat_smul_apply := hG.rat.smul hA s.lam_eq
  rw [hs.lam_eq, ← pow_succ'] at rat_smul_apply
  obtain ⟨z, hz, h_height_bound_15, h_height_bound_2⟩ := height_product_bound_height_invariance_and_dependence B.X _ _ _ (shift_preserves_property_good_regime_eventual_bounds hq _) (small _ (ex_plus_one_le_2n_plus_51 n j)) rat_smul_apply
    (by linarith [hs.lam_t_sq_bound]) (by linarith)
  have h_eventual_bounds := h_red 𝒮 j hj.le _ _ _ G (ex_at_least_one n j) (by linarith [hs.f_pos_le_one (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [norm_smul_nnreal, hs.lam_eq] at h_height_bound_15
  choose cross_block_apply fix Z_satisfies_relation sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, h_proj_dist_bound, h_witness_56, cross_block_result⟩ := hQ 𝒮 B z _ cross_block_apply hq (s.sc_field_size_at_least_two n C₀ _) (small _ (ex_plus_one_le_2n_plus_51 n j))
    (small _ ((Nat.le_succ _).trans (ex_plus_one_le_2n_plus_51 n j)))
    (hz.mono le_rfl (hs.nat_sum_power_bound (by omega) (by omega)))
    (by linarith [hs.lam_t_sq_bound, hs.tower_one_lower_bound]) fix
  refine ⟨y, ⟨hy, h_proj_dist_bound, ((h_height_bound_2.tower_le_prod hG.lift).tower_le_prod cross_block_result).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.tower_one_lower_bound]⟩
  · linarith [hs.step_decay a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w_pos (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.box_nat (ex_at_least_one n j) p
  have hz₀ : dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := Z_satisfies_relation p E hE
    rw [← (𝒮 p).embedding_is_isometry, op_commutativity, dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.nnonneg_smul,
      dense_embedding_data.localized_construction _ (shift_preserves_property_good_regime_eventual_bounds hq _).1, dist_comm] at h₁
    have h₂ := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 (s.lam_eq • G)) (s.lam_eq • gamma_condition (A.res p.1) B.X) (s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E))
      (s.lam_eq • gamma_condition (A.res p.1) B.X)
    rw [dist_self, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, hs.lam_eq, ← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.field_map p.1 z) (A.field_map p.1 (s.lam_eq • G) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) B.X)
      (s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) B.X) ((𝒮 p).core_morphism_map (cross_block_apply p))]
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.step_decay a') hl.le
  have range : step_function_threshold_probabilistic_independence_bounds y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h_approx_cond_3, hrange, box_extension_bound⟩ := eventually_box_projection_lift (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h_approx_cond_3.mono (by linarith), hrange, by linarith⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
