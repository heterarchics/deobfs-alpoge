module
public import Proofs.equidistribution_covering_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.distance_iteration_bound
public import Proofs.approximate_eigenvector_bound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : bounded_height_framework_2.schanuel_constants_2.automorphic_data_axioms s n C₀ p)
  {T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.bounded_height_framework_2.schanuel_constants_2.smoothed_function_zeroth_coord_bound {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : hermitian_norm (s.s_eq_lam • algebraic_zeros_property W E) ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
  rw [gauss_valuation_smul, h.equals_lam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_lower_bound])).2 h.lam_pos_parameter_bounds_inequalities.le
  rw [gaussian_variance_eq_entropy hE.1, hE.H, ZMod.card]
  exact h.h_log_bound_15
include hj
omit [W.IsDense] in
theorem _root_.bounded_height_framework_2.schanuel_constants_2.G_j_E_norm_bound {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : hermitian_norm (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • T.G j E) ≤ 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
  rw [gauss_valuation_smul]
  refine mul_le_mul h.ceiling_of_times_lam.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_lower_bound])).2 (sup_det_nonneg _)
    (by linarith [h.lam_pos_parameter_bounds_inequalities])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.norm_moment_bound j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.le_eta, h.pair_n_le_m_plus_one, h.t_lower_bound]
omit [W.IsDense] in
theorem _root_.bounded_height_framework_2.schanuel_constants_2.lift_norm_bound {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : hermitian_norm (T.q j E) ≤ 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
  refine (T.cocycle_norm_bound j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lam_pos_parameter_bounds_inequalities]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_lower_bound], by nlinarith [h.pair_n_le_m_plus_one, h.t_lower_bound]⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.approximation_existence_sieve_projection_bounds_2 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (product_finite_type → ZMod q) → W.M.F} {X : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'}
    (hS : approx_condition_A T j δ yo) (hP : approx_condition_C T j δ (2 * q') yo) (hu : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X X')) {E₀ : product_finite_type → ZMod (p ^ n)}
    (h_action_data : proper_analytic_action_data E₀) (h_prob_neq_bound : probability_x (fun ω => E₀ ω ≠ real_span_lie _ (term_inv X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (ratio_le_sum_cross : hermitian_norm (proj_onto_special_set (proj_onto_config_range X' (ρ • yo X ⊞₂ s.s_eq_lam • algebraic_zeros_property W (poly_aeval X (term_inv X'))))) ≤ δ) :
    ∃ yh, approx_condition_D T j (5 * ε) yh ∧
      ∀ E, zmod_equidistribution_main s E (term_inv X') → dist (proj_onto_config_range X' (ρ • yo X ⊞₂ s.s_eq_lam • algebraic_zeros_property W (poly_aeval X (term_inv X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨prob_indep_bound, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  obtain ⟨hypotheses_implication_chain, main_theorem_chain_3_main_implication_chains⟩ := h.weight_nnratio 4
  obtain ⟨per_vertex_budget, main_theorem_chain_2_main_implication_chains⟩ := h.weight_nnratio 3
  have h_one_le_rho : (1 : ℝ) ≤ ρ := hρ
  have h_delta_le_rho_delta : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) h_one_le_rho
  have rho_cont_diff : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := mul_nonneg h.lam_pos_parameter_bounds_inequalities.le (by linarith [h.t_lower_bound])
  have hlt' : s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ ρ * (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := le_mul_of_one_le_left hlt h_one_le_rho
  have eqv : Eqv (conditional_modular_form_map s.s_eq_lam ρ yo : (product_finite_type → ZMod (p ^ n)) → W.M.F) := conditional_map_is_equivalence s.s_eq_lam ρ hS.eqv
  have up := approximation_property_of_lift hj hS.eqv hP (by linarith) s.s_eq_lam ρ
  obtain ⟨E₁, h_equidistributed_exists, h_disagreement_min, h_equidistributed_min⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := real_span_lie (p ^ n) (term_inv X')) iX.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properti) h_action_data
  replace h_equidistributed_min := h_equidistributed_min.trans h_prob_neq_bound
  have d₁ := bounded_height_framework_2.schanuel_constants_2.distance_bound_with_independence hj h hS (ρ := ρ) hq hP (by linarith [h.power_monotone_in_exponent_sieve_parameter_estimates]) (by linarith) prob_indep_bound h_equidistributed_exists h_disagreement_min.symm
    (h_equidistributed_min.trans (by linarith))
  have hν : ∀ E : product_finite_type → ZMod (p ^ n), proper_analytic_action_data E → hermitian_norm (proj_onto_special_set (conditional_modular_form_map s.s_eq_lam ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [eqv_independent_of_enumeration eqv hE h_equidistributed_exists]
    refine (norm_of_map_bounded _ _).trans ((add_le_add ratio_le_sum_cross ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := bounded_height_framework_2.schanuel_constants_2.distance_bound_iteration hj h hS h_pow_bound_3 hρ (D := 3 * ρ * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) (fun E E' hE h_k_exists_2 => by
    refine (norm_subadditive_sieve_projection_bounds _ _).trans ?_
    rw [gauss_valuation_smul]
    linarith [bounded_height_framework_2.schanuel_constants_2.smoothed_function_zeroth_coord_bound (W := W) h h_k_exists_2, mul_le_mul_of_nonneg_left (bounded_height_framework_2.schanuel_constants_2.lift_norm_bound (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam)
    (h.ceiling_of_times_lam.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) h_one_le_rho)) up
    (fun E E' hE => by simpa only [mul_smul] using distance_bound_under_shift hj hS.eqv hP (by linarith) s.s_eq_lam ρ hE)
    (D := 3 * ρ * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) (fun E E' hE h_k_exists_2 => by
      refine (norm_subadditive_sieve_projection_bounds _ _).trans ?_
      rw [mul_smul, gauss_valuation_smul ρ]
      linarith [show hermitian_norm (s.lam.toNNReal • algebraic_zeros_property W E) ≤ _ from bounded_height_framework_2.schanuel_constants_2.smoothed_function_zeroth_coord_bound h hE,
        mul_le_mul_of_nonneg_left (bounded_height_framework_2.schanuel_constants_2.G_j_E_norm_bound (T := T) h hj h_k_exists_2) ρ.coe_nonneg]) hν
  refine ⟨conditional_modular_form_map s.s_eq_lam ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := of_target h.J_at_least_two h.log_card_zmod_p_pow_n_le_J eqv up h_equidistributed_exists hE.1
    ((prob_union_bound_modular_update_probability_2 h_equidistributed_min hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.rho_times_defect_at_most_one (ϱ := s.s_eq_lam) (by rw [h.equals_lam]; linarith [h.lam_pos_parameter_bounds_inequalities])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
