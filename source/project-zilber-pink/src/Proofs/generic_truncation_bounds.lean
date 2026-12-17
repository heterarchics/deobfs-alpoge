module
public import Proofs.equidistribution_independence_3
public import Proofs.fiber_card_equidistribution
public import Proofs.probabilistic_independence_map
import Proofs.modular_lintegral_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.eventually_prime_splitting_bounds
public import Proofs.schanuel_filter_bounds
public import Proofs.local_approximation_property
public import Proofs.noncollision_error_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
section zmod_equidistribution_main
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end zmod_equidistribution_main
theorem _root_.bounded_height_framework.schanuel_constants_2.box_independence_eventually (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k), ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (inv_apply_2 B.Y) ∧
      Indep B.X (pair_height_add B.Y E) ∧ (∀ v, loc_action (B.g v) E = E) ∧ ∀ v ≤ s.sc_J_pow_floor C₀ + 1,
      probability_x (fun ω => lift_zmod_equidistribution_approximation p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ lift_zmod_equidistribution_approximation p.1 n (coprimality_of_Z_up B.X (fun ω => v * inv_apply_2 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_X_satisfies_property n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.eventually_lift_to_zmod,
    bounded_height_framework.schanuel_constants_2.eventually_ratio_le_J_inv_pow4 n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s nilpotent_vector_in_span hat wrap left_kernel_of_one_minus_eps p k hk B
  obtain ⟨hX, hY, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _))
  obtain ⟨E₀, h_disjoint_surj_3⟩ := hat (nilpotent_vector_in_span _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, residue_field_alg_instance, mem_pow_mul_E⟩ := exists_independent_extension_with_invariance B h_disjoint_surj_3
  refine ⟨E, hE, residue_field_alg_instance, mem_pow_mul_E, fun v boolean_component_weight => (bound_on_noncollision_probability hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.sc_J_pow_floor C₀ + 1 : ℕ) * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ)) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.bounded_height_framework.schanuel_constants_2.closeness_of_dense_maps_under_small_disagreement (n C₀ : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)), ∀ j < n, ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_entropy_bound 2 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_log_pow_le_J n C₀,
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 8 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s mutual_info_fano_fintype log ⟨_, hi⟩ hl left_kernel_of_one_minus_eps p W _
    T j hj L L' hL hL' h
  have unit_factor_two : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have Z_satisfies_relation := equidistribution_distance_bound_probabilistic_independence_bounds (T.h_eqv_measurable j hj).eqv (iff_not_succ.1 (T.Q_leq_hom_subgroup j hj)) hL hL' h unit_factor_two
  have score_function := mutual_info_fano_fintype _ _ (by positivity) le_rfl (log p)
  have small : s.sc_inv_lam_pow_c 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at Z_satisfies_relation
  refine Z_satisfies_relation.trans (le_trans ?_ (score_function.trans small))
  gcongr
  nlinarith
theorem _root_.bounded_height_framework.schanuel_constants_2.dist_bound_for_truncated_map (n C₀ : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)), ∀ j < n, ∀ a : ℝ≥0, s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, proper_analytic_action_data (pair_height_add E₁ E₂) →
    dist (epsilon_lift T j E₁ E₂ c) ((epsilon_lift T j E₁ E₂ c).is_rat_trunc a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_dist_bound 17 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t (1600 * (n + 1)) (bounded_height_framework.schanuel_constants_2.sixteen_hundred_n_plus_one_le_T n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := uniformity_scaled_pair hE c
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hL
  have hG : p_adic_norm_formula (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.norm_moment_bound j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : p_adic_norm_formula (epsilon_lift T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (norm_nonneg_normed_cone_structure_3 _) (by linarith)
    linarith [add_subadditive_norm (T.q j (height_inv_real_le_two E₁ E₂ c)) (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E₂), norm_smul_nnreal (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) (T.G j E₂),
      T.cocycle_norm_bound j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.moment_bound j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := by gcongr; linarith
    _ = s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.bounded_height_framework.schanuel_constants_2.dist_bound_for_small_scale : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0), subgaussian_moment_bound x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * p_adic_norm_formula x ^ 2 ≤ a ^ 2 → epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * dist x (x.is_rat_trunc a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_dist_bound 19 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 1 17 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J] with s clip sc_inv_lam_pow_c ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have Z_satisfies_relation := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi Z_satisfies_relation dist_nonneg (by linarith)).trans (by simpa using sc_inv_lam_pow_c)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
