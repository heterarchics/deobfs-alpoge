module

public import Proofs.approx_pair_shift_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

theorem equivalence_invariant_under_relabeling {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ]
    {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') :
    proj_onto_set (x E) = proj_onto_set (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 h_k_exists_2.1 (independent_implies_2 hE h_k_exists_2)
  subst hg
  rw [← hx g E hE]
  exact ((projection_idempotent_invariant g (x E)).1).symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : large_params_struct s n C₀ p) {T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem scaled_sum_bound_sieve_projection_bounds {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : norm_from_origin (s.lam_eq • kernel_quotient_path_construction W E) ≤ s.lam * s.t := by
  have sq := norm_sq_W_eq_H (W := W) hE.1
  rw [hE.H, ZMod.card] at sq
  rw [norm_smul_nnreal, h.sieve_equals_lambda]
  nlinarith [norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W E), h.t_lower_bound, h.h_log_bound_48, h.lam_is_positive]

include hj
omit [W.IsDense] in
theorem norm_bound_of_G {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    norm_from_origin (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have : norm_from_origin (T.G j E) ≤ s.t := by
    nlinarith [(T.norm_moment_bound j hj.le E hE).1, norm_nonneg_normed_cone_structure_3 (T.G j E), h.n_le_two_en, h.t_lower_bound,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.le_good_regime_parameter_bounds]
  rw [norm_smul_nnreal]
  exact mul_le_mul h.lam_scaled_by_normalized_value_bounds.2 this (norm_nonneg_normed_cone_structure_3 _) (by linarith [h.lam_is_positive])

omit [W.IsDense] in
theorem q_norm_bound {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : norm_from_origin (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.cocycle_norm_bound j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lam_is_positive]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_lower_bound], by nlinarith [h.n_le_two_en, h.t_lower_bound]⟩

theorem scaled_cardinality {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_pow_bound_8 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε)
    (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε) (e₃ : √(s.lam ^ 2 / ρ) ≤ ε)
    {yo : (product_finite_type → ZMod q) → W.M.F} {X : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (hS : approx_condition_A T j δ yo)
    (hP : two_condition_approximation_structure T j δ (2 * q') yo) (hu : uniform_random_variable (shifted_pair X X')) {E₀ : product_finite_type → ZMod (p ^ n)}
    (h_action_data_2 : uniform_random_variable E₀) (h_prob_neq_bound : probability_x (fun ω => E₀ ω ≠ slice_by_fixed_q _ (lift_vec_to_O X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (boolean_component_weight : norm_from_origin (proj_onto_set (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X (lift_vec_to_O X'))))) ≤ δ) :
    ∃ yh, approx_condition_D T j (5 * ε) yh ∧
      ∀ E, zmod_equidistribution_main s E (lift_vec_to_O X') →
        dist (preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X (lift_vec_to_O X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨prob_indep_bound_2, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have r1 : (1 : ℝ) ≤ ρ := hρ
  have moller_formula : δ ≤ ρ * δ := by nlinarith
  have rr : (ρ : ℝ) ≤ ρ * δ := by nlinarith
  have lt : 0 ≤ s.lam * s.t := mul_nonneg h.lam_is_positive.le (by linarith [h.t_lower_bound])
  have h_lam_mul_le_rho : s.lam * s.t ≤ ρ * (s.lam * s.t) := by nlinarith
  have conjecture_main := h.per_vertex_budget 4
  have modular_form_estimates := h.per_vertex_budget 3
  set y := preserves_truncation X' (ρ • yo X ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X (lift_vec_to_O X')))
  set yh := (construct_height_function s.lam_eq ρ yo : (product_finite_type → ZMod (p ^ n)) → W.M.F)
  have eqv : Eqv yh := shift_is_equidecomposition s.lam_eq ρ hS.eqv
  have up := shift_satisfies_delta_condition hj hS.eqv hP (by linarith) s.lam_eq ρ
  obtain ⟨A, pi_pow_mem_A, iA, norm_sup⟩ := exists_uniform_disagreeing (V := slice_by_fixed_q (p ^ n) (lift_vec_to_O X')) iX.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properti) h_action_data_2
  have norm_diff_eq := norm_sup.trans h_prob_neq_bound
  have singleton_lift_bound : dist y (yh A) ≤ ρ * (3 * δ + 1) :=
    approximation_distance_bound_sieve_projection_bounds_4 hj h hS hq hP (by linarith [h.p_pow_n_le_p_pow_n_plus_one_sieve_parameter_estimates_3]) (by linarith) prob_indep_bound_2 pi_pow_mem_A iA.symm
      (norm_diff_eq.trans (by linarith))
  have hν : ∀ E, uniform_random_variable E → norm_from_origin (proj_onto_set (yh E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [equivalence_invariant_under_relabeling eqv hE pi_pow_mem_A]
    have := (norm_of_projection_le_self _ _).trans (add_le_add boolean_component_weight ((dist_comm _ _).trans_le singleton_lift_bound))
    linarith
  have lo := low hj h hS h_pow_bound_8 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE h_k_exists_2 => by
    have := mul_le_mul_of_nonneg_left (q_norm_bound (T := T) h hj hE) ρ.coe_nonneg
    have := scaled_sum_bound_sieve_projection_bounds (W := W) h h_k_exists_2
    refine (norm_subadditive_norm_group_action_properties _ _).trans ?_
    rw [norm_smul_nnreal]; linarith) hν
  have hc : s.lam ≤ ((ρ * epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam : ℝ≥0) : ℝ) := by
    push_cast; nlinarith [h.lam_scaled_by_normalized_value_bounds.1, h.lam_is_positive]
  have hi := high hj (T := T) eqv hc up
    (fun E E' hE => by simpa only [mul_smul] using shift_by_p_distance_bound hj hS.eqv hP (by linarith) s.lam_eq ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE h_k_exists_2 => by
      have := mul_le_mul_of_nonneg_left (norm_bound_of_G (T := T) h hj h_k_exists_2) ρ.coe_nonneg
      have : norm_from_origin (s.lam.toNNReal • kernel_quotient_path_construction W E) ≤ s.lam * s.t := scaled_sum_bound_sieve_projection_bounds h hE
      refine (norm_subadditive_norm_group_action_properties _ _).trans ?_
      rw [mul_smul, norm_smul_nnreal ρ]; linarith) hν
  refine ⟨yh, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (lo E E' hE).trans (by linarith),
    fun E E' hE => (hi E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have T_r_injective : probability_x (fun ω => A ω ≠ E ω) ≤ _ := measure_subadditivity_union norm_diff_eq hE.2 fun ω h₁ h₂ =>
    not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
  have lift_of_set_bound := Z_satisfies_relation h.sieve_J_at_least_two h.log_card_zmod_pow_le_J_sieve_parameter_estimates_3 eqv up pi_pow_mem_A hE.1 (T_r_injective.trans (by linarith))
  have := h.rho_times_le_one_sieve_parameter_estimates_3 (ϱ := s.lam_eq) (by rw [h.sieve_equals_lambda]; linarith [h.lam_is_positive])
  linarith [dist_triangle y (yh A) (yh E)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
