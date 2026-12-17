module
public import Proofs.good_regime_bounds_2
import Proofs.submodule_vanishing_filter
public import Proofs.schanuel_growth_parameters
public import Proofs.commutator_defect_bounds
public import Proofs.rational_approximation_2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.bounded_height_framework_2.schanuel_constants_2.base_case_predicate (a : ℕ) : bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ 0 a 0 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.good_state_ae] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.zero_2 hA).mono (by linarith [hs.t]) (by simp), almost_every_def.ramsey_of_always (hs.w_pos a).le fun p E hE => ?_⟩
  have red : A.fiber_map_x p.1 0 = 0 := norm_eq_zero_iff_normed_cone_structure.1 ((map_preserves_lattice_configuration_box_element_3 p.1 0).2.trans norm_zero_normed_cone_structure_2)
  beta_reduce
  rw [red, (𝒮 p).T.S_G_at_zero_is_zero E hE.1, dense_embedding_data.map_preserves_zero_core_morphism_isometry_2, dist_self]
  exact (hs.w_pos a).le
include h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.gaussian_weighted_cutoff {j a c : ℕ} (h : bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ 𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s,
    ∃ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure d 𝒮 B G ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) := by
  filter_upwards [h,
    bounded_height_framework_2.schanuel_constants_2.eventually_condition n h₀] with s h h_good_regime 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (h_good_regime (ex n j) 0 (ex_lower_bound_good_regime_eventual_bounds n j)) (int_lift_abs_le_q _)
  obtain ⟨I, hI⟩ := finitely_supported_implies_exists_index hG.fin
  obtain ⟨l, hl⟩ := index_not_in_finite_set (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (insert (valuation_subring_not_mem_iff (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := box_existence (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (s.sc_lower_bound_sc_parameter_definitions n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventual_bound_on_complexity
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (term_inv (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) → hermitian_norm G ≤ 2 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_existence_E n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_gap_bound_good_regime_eventual_bounds_3 n,
    bounded_height_framework_2.schanuel_constants_2.eventually_positive h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := almost_every_def.almost_every_nonempty lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := norm_triangle_inequality_metric_norm_inequalities (A.fiber_map_x p.1 G) ((𝒮 p).map_2 ((𝒮 p).T.G j E))
  rw [(map_preserves_lattice_configuration_box_element_3 p.1 G).2, (dense_embedding_data.map_preserves_invariants _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventual_rational_approximation (k c : ℕ) (hk : 2 ≤ k)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 36 * k + 183 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) (c_bound_2 : c + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (entropy_binary_bound : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → bounded_height_framework_2.schanuel_constants_2.choice_admissibility s q → bounded_height_framework_2.schanuel_constants_2.choice_admissibility s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) (entropy_binary_bound p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (proj_onto_config_range B.X w) ≤ s.sc_inv_lam_pow_c 2 ∧
      hermitian_norm w ≤ 3 * hermitian_norm z + s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 5 + 20 ∧ almost_every_def (s.sc_inv_lam_pow_c 1) fun p =>
        let e := 3 * dist (A.fiber_map_x p.1 z) ((𝒮 p).map_2 (entropy_binary_bound p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B (entropy_binary_bound p)
        dist (B.g 6 • A.fiber_map_x p.1 w) ((𝒮 p).map_2 (proj_onto_config_range B.Box_g6_eval u)) ≤ e ∧ hermitian_norm (proj_onto_special_set u) ≤ e ∧ hermitian_norm (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval u)) ≤ e) := by
  obtain ⟨C₁, normalized_approx, hQ⟩ := bounded_height_framework_2.schanuel_constants_2.box_approximation_with_height_control (n := n) hA h₀ k (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.good_state_ae,
    hQ,
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s hs hQ left_kernel_of_one_minus_eps 𝒮 q q' B z R entropy_binary_bound hq hq' sq sq' hz hR fix
  clear h_shift_bound c_bound_2 normalized_approx
  unfold bounded_height_framework_2.schanuel_constants_2.choice_admissibility at sq sq'
  have ht := hs.good_state_pos
  obtain ⟨w, hw, of_target, h_red, red⟩ := hQ 𝒮 B z R _ entropy_binary_bound hq hq' (by linarith [sq_nonneg (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)]) hz
    (by linarith [hs.q_pow_ge_one k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, of_target.trans (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 hk), h_red.trans ?_, red.mono (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (by omega)) fun _ h => h⟩
  · linarith [hs.lam_t_sq_bound, hs.two_pow_q_le_C hk, hs.q_pow_ge_one k]
  · linarith [hs.valuation_pow_lt_iff (show c < c + C₁ + 1 by omega), hs.valuation_pow_lt_iff (show C₁ < c + C₁ + 1 by omega),
      hs.q_pow_ge_one (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lam_pos_parameter_bounds_inequalities]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.one_2 (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : 3 * a' + 9 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure d 𝒮 B G ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) →
    ∃ y, bounded_height_framework_2.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a') ∧ hermitian_norm y ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam)) := by
  obtain ⟨a₁, normalized_approx, hloc⟩ := bounded_height_framework_2.schanuel_constants_2.dense_subspace_approximation_existence n h₀ (a' + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C₁, h_m, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_step hA h₀ 2 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_c3, hQ⟩ := bounded_height_framework_2.schanuel_constants_2.eventual_rational_approximation (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.good_state_ae,
    hloc,
    height_product_bound_height_invariance_and_dependence,
    hQ,
    bounded_height_framework_2.schanuel_constants_2.eventually_log_bound n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_existence_E n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventual_bound_on_complexity (A := A) (n := n) h₀,
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 (c + 1) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (a₁ + a' + 2) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_lam_one_le 1 (a' + 1) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))]
    with s hs hloc height_product_bound_height_invariance_and_dependence hQ small hat h_red left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮 j hj B G hG
  clear h_growth_bound_2 h_shift_bound normalized_approx h_m h_c3
  set ε := (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (a₁ + a' + 2)
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have ht := hs.t
  have hlt : 100 * (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 := by nlinarith [hs.good_state_sq_bound]
  have l_ne_one : 100 * s.lam ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by nlinarith
  have hq := s.sc_lower_bound_sc_parameter_definitions n C₀ (ex n j + 1)
  have rat_smul_apply := hG.rat.smul hA s.s_eq_lam
  rw [hs.s_eq_lam, ← pow_succ'] at rat_smul_apply
  obtain ⟨z, hz, h_height_bound_14, h_height_bound_2⟩ := height_product_bound_height_invariance_and_dependence B.X _ _ _ (construction_satisfies_property_good_regime_eventual_bounds hq _) (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n j)) rat_smul_apply
    (by linarith [hs.lam_t_sq_bound]) (by linarith)
  have h_eventual_bounds := h_red 𝒮 j hj.le _ _ _ G (ex_lower_bound_good_regime_eventual_bounds n j) (by linarith [hs.pos_bounded (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [gauss_valuation_smul, hs.s_eq_lam] at h_height_bound_14
  choose entropy_binary_bound fix of_target sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, h_proj_dist_bound, h_witness_66, cross_block_result⟩ := hQ 𝒮 B z _ entropy_binary_bound hq (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n j))
    (small _ ((Nat.le_succ _).trans (ex_upper_bound_probabilistic_independence_bounds_2 n j)))
    (hz.mono le_rfl (hs.nat_sum_power_bound (by omega) (by omega)))
    (by linarith [hs.lam_t_sq_bound, hs.sigma_tendsto_at_top]) fix
  refine ⟨y, ⟨hy, h_proj_dist_bound, ((h_height_bound_2.holds_for_and hG.lift).holds_for_and cross_block_result).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.sigma_tendsto_at_top]⟩
  · linarith [hs.succ_bound a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w_pos (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.box_nat (ex_lower_bound_good_regime_eventual_bounds n j) p
  have hz₀ : dist (A.fiber_map_x p.1 z) ((𝒮 p).map_2 (entropy_binary_bound p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := of_target p E hE
    rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2, add2_comm, dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_nnneg_smul,
      dense_embedding_data.map_commutes_with_locus _ (construction_satisfies_property_good_regime_eventual_bounds hq _).1, dist_comm] at h₁
    have h₂ := shift_isometry (A.fiber_map_x p.1 (s.s_eq_lam • G)) (s.s_eq_lam • algebraic_zeros_property (A.res p.1) B.X) (s.s_eq_lam • (𝒮 p).map_2 ((𝒮 p).T.G j E))
      (s.s_eq_lam • algebraic_zeros_property (A.res p.1) B.X)
    rw [dist_self, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.s_eq_lam, ← adelic_structure.proj_smul_x] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.fiber_map_x p.1 z) (A.fiber_map_x p.1 (s.s_eq_lam • G) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) B.X)
      (s.s_eq_lam • (𝒮 p).map_2 ((𝒮 p).T.G j E) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) B.X) ((𝒮 p).map_2 (entropy_binary_bound p))]
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.succ_bound a') hl.le
  have range : step_function_bounded_support_probabilistic_independence_bounds y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h_approx_cond_2, hrange, box_extension_bound⟩ := box_extension_with_bound (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h_approx_cond_2.mono (by linarith), hrange, by linarith⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
