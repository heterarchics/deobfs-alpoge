module

public import Proofs.approx_pair_shift_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

theorem equivalence_invariant_under_relabeling {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ]
    {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') :
    proj_onto_set (x E) = proj_onto_set (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 h_k_exists_3.1 (independent_implies hE h_k_exists_3)
  subst hg
  rw [← hx g E hE]
  exact ((projection_idempotent_invariant g (x E)).1).symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : automorphic_data_axioms s n C₀ p) {T : flat_sequence W n s.lam s.inv_sq} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem smoothed_function_zeroth_coord_bound {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : p_adic_norm_formula (s.lam_eq • gamma_condition W E) ≤ s.lam * s.t := by
  have sq := norm_sq_W_eq_H (W := W) hE.1
  rw [hE.H, ZMod.card] at sq
  rw [norm_smul_nnreal, h.equals_lam]
  nlinarith [norm_nonneg_normed_cone_structure_3 (gamma_condition W E), h.t_lower_bound, h.h_log_bound_17, h.lam_pos_parameter_bounds_inequalities]

include hj
omit [W.IsDense] in
theorem norm_bound_of_G {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    p_adic_norm_formula (epsilon_bound_v2 s.inv_sq s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have : p_adic_norm_formula (T.G j E) ≤ s.t := by
    nlinarith [(T.norm_moment_bound j hj.le E hE).1, norm_nonneg_normed_cone_structure_3 (T.G j E), h.discriminant_n_bound, h.t_lower_bound,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.le_good_regime_parameter_bounds]
  rw [norm_smul_nnreal]
  exact mul_le_mul h.ceiling_of_times_lam.2 this (norm_nonneg_normed_cone_structure_3 _) (by linarith [h.lam_pos_parameter_bounds_inequalities])

omit [W.IsDense] in
theorem q_norm_bound {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : p_adic_norm_formula (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.cocycle_norm_bound j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lam_pos_parameter_bounds_inequalities]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_lower_bound], by nlinarith [h.discriminant_n_bound, h.t_lower_bound]⟩

theorem scaled_cardinality {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε)
    (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε) (e₃ : √(s.lam ^ 2 / ρ) ≤ ε)
    {yo : (saturation_set → ZMod q) → W.M.F} {X : saturation_set → ZMod q} {X' : saturation_set → ZMod q'} (hS : approx_condition_A T j δ yo)
    (hP : two_condition_approximation_structure T j δ (2 * q') yo) (hu : proper_analytic_action_data (pair_height_add X X')) {E₀ : saturation_set → ZMod (p ^ n)}
    (h_action_data : proper_analytic_action_data E₀) (h_prob_neq_bound : probability_x (fun ω => E₀ ω ≠ real_span_lie _ (inv_apply_2 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (boolean_component_weight : p_adic_norm_formula (proj_onto_set (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X'))))) ≤ δ) :
    ∃ yh, approx_condition_D T j (5 * ε) yh ∧
      ∀ E, zmod_equidistribution_main s E (inv_apply_2 X') →
        dist (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨prob_indep_bound, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have r1 : (1 : ℝ) ≤ ρ := hρ
  have moller_formula : δ ≤ ρ * δ := by nlinarith
  have rr : (ρ : ℝ) ≤ ρ * δ := by nlinarith
  have lt : 0 ≤ s.lam * s.t := mul_nonneg h.lam_pos_parameter_bounds_inequalities.le (by linarith [h.t_lower_bound])
  have h_lam_mul_le_rho : s.lam * s.t ≤ ρ * (s.lam * s.t) := by nlinarith
  have conjecture_main := h.weight_nnratio 4
  have strip_domain_existence := h.weight_nnratio 3
  set y := preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X')))
  set yh := (conditional_modular_form_map s.lam_eq ρ yo : (saturation_set → ZMod (p ^ n)) → W.M.F)
  have eqv : Eqv yh := shift_is_equidecomposition s.lam_eq ρ hS.eqv
  have up := shift_satisfies_delta_condition hj hS.eqv hP (by linarith) s.lam_eq ρ
  obtain ⟨A, pi_pow_mem_A, iA, bound_chain_for⟩ := exists_uniform_disagreeing (V := real_span_lie (p ^ n) (inv_apply_2 X')) iX.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) h_action_data
  have norm_diff_eq := bound_chain_for.trans h_prob_neq_bound
  have lift_lower_bound_lift_bound_transfer : dist y (yh A) ≤ ρ * (3 * δ + 1) :=
    distance_bound_with_independence hj h hS hq hP (by linarith [h.power_monotone_in_exponent_sieve_parameter_estimates]) (by linarith) prob_indep_bound pi_pow_mem_A iA.symm
      (norm_diff_eq.trans (by linarith))
  have hν : ∀ E, proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (yh E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [equivalence_invariant_under_relabeling eqv hE pi_pow_mem_A]
    have := (norm_triangle_inequality_via_projection _ _).trans (add_le_add boolean_component_weight ((dist_comm _ _).trans_le lift_lower_bound_lift_bound_transfer))
    linarith
  have lo := low hj h hS h_pow_bound_3 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE h_k_exists_3 => by
    have := mul_le_mul_of_nonneg_left (q_norm_bound (T := T) h hj hE) ρ.coe_nonneg
    have := smoothed_function_zeroth_coord_bound (W := W) h h_k_exists_3
    refine (add_subadditive_norm _ _).trans ?_
    rw [norm_smul_nnreal]; linarith) hν
  have hc : s.lam ≤ ((ρ * epsilon_bound_v2 s.inv_sq s.lam : ℝ≥0) : ℝ) := by
    push_cast; nlinarith [h.ceiling_of_times_lam.1, h.lam_pos_parameter_bounds_inequalities]
  have hi := high hj (T := T) eqv hc up
    (fun E E' hE => by simpa only [mul_smul] using shift_by_p_distance_bound hj hS.eqv hP (by linarith) s.lam_eq ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE h_k_exists_3 => by
      have := mul_le_mul_of_nonneg_left (norm_bound_of_G (T := T) h hj h_k_exists_3) ρ.coe_nonneg
      have : p_adic_norm_formula (s.lam.toNNReal • gamma_condition W E) ≤ s.lam * s.t := smoothed_function_zeroth_coord_bound h hE
      refine (add_subadditive_norm _ _).trans ?_
      rw [mul_smul, norm_smul_nnreal ρ]; linarith) hν
  refine ⟨yh, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (lo E E' hE).trans (by linarith),
    fun E E' hE => (hi E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have joint_condition_transfer : probability_x (fun ω => A ω ≠ E ω) ≤ _ := measure_subadditivity_union norm_diff_eq hE.2 fun ω h₁ h₂ =>
    not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
  have lift_upper_bound_lift_bound_transfer := Z_satisfies_relation h.J_at_least_two h.log_card_zmod_p_pow_n_le_J eqv up pi_pow_mem_A hE.1 (joint_condition_transfer.trans (by linarith))
  have := h.rho_times_defect_at_most_one (ϱ := s.lam_eq) (by rw [h.equals_lam]; linarith [h.lam_pos_parameter_bounds_inequalities])
  linarith [dist_triangle y (yh A) (yh E)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
