module
public import Proofs.approx_pair_shift_bound
public import Proofs.schanuel_growth_parameters
public import Proofs.distance_iteration_bound
public import Proofs.sieve_projection_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : bounded_height_framework.schanuel_constants_2.automorphic_data_axioms s n C₀ p)
  {T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.bounded_height_framework.schanuel_constants_2.smoothed_function_zeroth_coord_bound {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : p_adic_norm_formula (s.lam_eq • gamma_condition W E) ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by
  rw [norm_smul_nnreal, h.equals_lam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_lower_bound])).2 h.lam_pos_parameter_bounds_inequalities.le
  rw [norm_sq_W_eq_H hE.1, hE.H, ZMod.card]
  exact h.h_log_bound_17
include hj
omit [W.IsDense] in
theorem _root_.bounded_height_framework.schanuel_constants_2.norm_bound_of_G {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : p_adic_norm_formula (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) ≤ 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by
  rw [norm_smul_nnreal]
  refine mul_le_mul h.ceiling_of_times_lam.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_lower_bound])).2 (norm_nonneg_normed_cone_structure_3 _)
    (by linarith [h.lam_pos_parameter_bounds_inequalities])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.norm_moment_bound j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.le_good_regime_parameter_bounds, h.discriminant_n_bound, h.t_lower_bound]
omit [W.IsDense] in
theorem _root_.bounded_height_framework.schanuel_constants_2.q_norm_bound {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : p_adic_norm_formula (T.q j E) ≤ 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by
  refine (T.cocycle_norm_bound j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lam_pos_parameter_bounds_inequalities]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_lower_bound], by nlinarith [h.discriminant_n_bound, h.t_lower_bound]⟩
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_existence_sieve_projection_bounds_2 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (saturation_set → ZMod q) → W.M.F} {X : saturation_set → ZMod q} {X' : saturation_set → ZMod q'}
    (hS : approx_condition_A T j δ yo) (hP : two_condition_approximation_structure T j δ (2 * q') yo) (hu : proper_analytic_action_data (pair_height_add X X')) {E₀ : saturation_set → ZMod (p ^ n)}
    (h_action_data : proper_analytic_action_data E₀) (h_prob_neq_bound : probability_x (fun ω => E₀ ω ≠ real_span_lie _ (inv_apply_2 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (boolean_component_weight : p_adic_norm_formula (proj_onto_set (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X'))))) ≤ δ) :
    ∃ yh, approx_condition_D T j (5 * ε) yh ∧
      ∀ E, zmod_equidistribution_main s E (inv_apply_2 X') → dist (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨prob_indep_bound, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨iterated_ack_right_bound, existence_bound_nat_param⟩ := h.weight_nnratio 4
  obtain ⟨per_vertex_budget, cancellation_mod_three⟩ := h.weight_nnratio 3
  have h_one_le_rho_2 : (1 : ℝ) ≤ ρ := hρ
  have h_delta_le_rho_delta : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) h_one_le_rho_2
  have rho_cont_diff : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := mul_nonneg h.lam_pos_parameter_bounds_inequalities.le (by linarith [h.t_lower_bound])
  have hlt' : s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ ρ * (s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := le_mul_of_one_le_left hlt h_one_le_rho_2
  have eqv : Eqv (conditional_modular_form_map s.lam_eq ρ yo : (saturation_set → ZMod (p ^ n)) → W.M.F) := shift_is_equidecomposition s.lam_eq ρ hS.eqv
  have up := shift_satisfies_delta_condition hj hS.eqv hP (by linarith) s.lam_eq ρ
  obtain ⟨E₁, h_equidistributed_exists, h_disagreement_min, h_equidistributed_min⟩ := exists_uniform_disagreeing (V := real_span_lie (p ^ n) (inv_apply_2 X')) iX.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) h_action_data
  replace h_equidistributed_min := h_equidistributed_min.trans h_prob_neq_bound
  have d₁ := bounded_height_framework.schanuel_constants_2.distance_bound_with_independence hj h hS (ρ := ρ) hq hP (by linarith [h.power_monotone_in_exponent_sieve_parameter_estimates]) (by linarith) prob_indep_bound h_equidistributed_exists h_disagreement_min.symm
    (h_equidistributed_min.trans (by linarith))
  have hν : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (conditional_modular_form_map s.lam_eq ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [equivalence_invariant_under_relabeling eqv hE h_equidistributed_exists]
    refine (norm_triangle_inequality_via_projection _ _).trans ((add_le_add boolean_component_weight ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := bounded_height_framework.schanuel_constants_2.distance_bound_iteration hj h hS h_pow_bound_3 hρ (D := 3 * ρ * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) (fun E E' hE h_k_exists_3 => by
    refine (add_subadditive_norm _ _).trans ?_
    rw [norm_smul_nnreal]
    linarith [bounded_height_framework.schanuel_constants_2.smoothed_function_zeroth_coord_bound (W := W) h h_k_exists_3, mul_le_mul_of_nonneg_left (bounded_height_framework.schanuel_constants_2.q_norm_bound (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam)
    (h.ceiling_of_times_lam.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) h_one_le_rho_2)) up
    (fun E E' hE => by simpa only [mul_smul] using shift_by_p_distance_bound hj hS.eqv hP (by linarith) s.lam_eq ρ hE)
    (D := 3 * ρ * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) (fun E E' hE h_k_exists_3 => by
      refine (add_subadditive_norm _ _).trans ?_
      rw [mul_smul, norm_smul_nnreal ρ]
      linarith [show p_adic_norm_formula (s.lam.toNNReal • gamma_condition W E) ≤ _ from bounded_height_framework.schanuel_constants_2.smoothed_function_zeroth_coord_bound h hE,
        mul_le_mul_of_nonneg_left (bounded_height_framework.schanuel_constants_2.norm_bound_of_G (T := T) h hj h_k_exists_3) ρ.coe_nonneg]) hν
  refine ⟨conditional_modular_form_map s.lam_eq ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := Z_satisfies_relation h.J_at_least_two h.log_card_zmod_p_pow_n_le_J eqv up h_equidistributed_exists hE.1
    ((measure_subadditivity_union h_equidistributed_min hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.rho_times_defect_at_most_one (ϱ := s.lam_eq) (by rw [h.equals_lam]; linarith [h.lam_pos_parameter_bounds_inequalities])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
