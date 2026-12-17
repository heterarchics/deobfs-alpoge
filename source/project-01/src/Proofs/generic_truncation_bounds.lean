module
public import Proofs.equidistribution_independence
public import Proofs.equidistribution_fiber_bounds
public import Proofs.probabilistic_independence_bounds_7
import Proofs.lattice_valuation_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.eventually_prime_splitting_bounds
public import Proofs.schanuel_filter_bounds
public import Proofs.local_approximation_property
public import Proofs.equidistribution_embedding

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
section zmod_equidistribution_main
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end zmod_equidistribution_main
theorem _root_.bounded_height_framework_2.schanuel_constants_2.box_independence_eventually (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k), ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (term_inv B.Y) ∧
      Indep B.X (computable_pair_computable_function_closure_5_2 B.Y E) ∧ (∀ v, loc_rename (B.g v) E = E) ∧ ∀ v ≤ s.sc_J_pow_floor C₀ + 1,
      probability_x (fun ω => project_x p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ project_x p.1 n (poly_aeval B.X (fun ω => v * term_inv B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_X_satisfies_property n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.eventually_lift_to_zmod,
    bounded_height_framework_2.schanuel_constants_2.eventually_ratio_bound n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s implies_sieve_eventually hat wrap left_kernel_of_one_minus_eps p k hk B
  obtain ⟨hX, hY, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (B.bool_generator (s.sc_lower_bound_sc_parameter_definitions _ _ _) (s.sc_lower_bound_sc_parameter_definitions _ _ _))
  obtain ⟨E₀, h_disjoint_surj_2⟩ := hat (implies_sieve_eventually _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, residue_field_alg_instance, next_n_formula⟩ := existence_independent_extension B h_disjoint_surj_2
  refine ⟨E, hE, residue_field_alg_instance, next_n_formula, fun v ratio_le_sum_cross => (collision_probability_bound_equidistribution_approximation hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.sc_J_pow_floor C₀ + 1 : ℕ) * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ)) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.bounded_height_framework_2.schanuel_constants_2.dense_map_continuity (n C₀ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)), ∀ j < n, ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_entropy_bound 2 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_log_power_bound n C₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 8 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s entropy_bound_expression log ⟨_, hi⟩ hl left_kernel_of_one_minus_eps p W _
    T j hj L L' hL hL' h
  have pair_of_fin2 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have of_target := equicontinuous_dist_bound (T.h_eqv_measurable j hj).eqv (top_le_preimage_iff_mem.1 (T.q_bounded_by_operator_norm j hj)) hL hL' h pair_of_fin2
  have threshold_power := entropy_bound_expression _ _ (by positivity) le_rfl (log p)
  have small : s.sc_inv_lam_pow_c 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at of_target
  refine of_target.trans (le_trans ?_ (threshold_power.trans small))
  gcongr
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.scaling_approximation_bound (n C₀ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)), ∀ j < n, ∀ a : ℝ≥0, s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    dist (local_height T j E₁ E₂ c) ((local_height T j E₁ E₂ c).is_unit_dilation a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_dist_bound 17 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t (1600 * (n + 1)) (bounded_height_framework_2.schanuel_constants_2.sixteen_hundred_n_plus_one_le_T n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := combined_seq_pair_property hE c
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
  have hG : hermitian_norm (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.norm_moment_bound j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : hermitian_norm (local_height T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (sup_det_nonneg _) (by linarith)
    linarith [norm_subadditive_sieve_projection_bounds (T.q j (linear_form_shift E₁ E₂ c)) (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • T.G j E₂), gauss_valuation_smul (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) (T.G j E₂),
      T.cocycle_norm_bound j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.moment_bound j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := by gcongr; linarith
    _ = s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.distortion_bound : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0), moment_bound_double_factorial x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * hermitian_norm x ^ 2 ≤ a ^ 2 → epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * dist x (x.is_unit_dilation a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_dist_bound 19 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 1 17 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s clip sc_inv_lam_pow_c ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have of_target := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi of_target dist_nonneg (by linarith)).trans (by simpa using sc_inv_lam_pow_c)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
