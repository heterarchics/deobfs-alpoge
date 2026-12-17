import Proofs.bilinear_form_bounds
import Proofs.diophantine_approximation_construction
import Proofs.ring_hom_instances
import Proofs.hypothesis_bundle_conjunction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem p_adic_lipschitz_scaling (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).scale_selection ((m : ℝ≥0) • y)) ((A.pl q).scale_selection ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl q).sub_unit_has_trivial_valuation y y') (Nat.cast_nonneg m)

private theorem p_adic_group_action_dist_bound (q : Nat.Primes) (g : exists_renaming_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).scale_selection ((m : ℝ≥0) • y)) ((A.pl q).scale_selection ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.embed_equivariant q g _ y ((A.pl q).scale_selection y)).1, A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
  exact p_adic_lipschitz_scaling q m (g • y) y

private theorem log_quadratic_inequality {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have nonvanishing_log_representation : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem field_lower_bound_on_Q (h : K.parameter_constraints_decaying_lambda_parameters) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.Q_pow_gap_exceeds_100_nat (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace step_condition_diophantine_approximation_construction
variable {R : approximation_data_diophantine_approximation_construction K dep τ} {q : Nat.Primes} {m : ℕ}

theorem reduction_property_main (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    R.approximation_condition_diophantine_approximation_construction q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have weighted_monomial_function := (K.level_bound_and_transfer_existence h (Z' := R.Z) 1 R.indexed_family_indep (fun α => (level_size_membership h α).2)
    (card_bound_Q15 h hs).1).2.1
  have hc := field_lower_bound_on_Q h
  have hy := (parameter_data_structure.representative_condition.approximation_distance_estimates h weighted_monomial_function R.lie_algebra_data_2 R.det_power_times_gamma.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).scale_selection ((m : ℝ≥0) • R.yp)) (R.scaled_base_element q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam_constant + (K.decaying_lambda 60 + K.decaying_lambda 60 + 1)) := by
    refine (p_adic_lipschitz_scaling q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, level_bilinear_form_bound h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.Q_pow_mul_div_cancel K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.Q_pow_gap_exceeds_100 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.normalized_squared_norm.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.decaying_lambda 59) = m * K.decaying_lambda 44 := by
    rw [mul_left_comm, h.Q_pow_mul_cancel (a := 15) (i := 44) rfl]
  have card_lower_bound_2 := h.Q_pow_gap_exceeds_100 (i := 0) (j := 2) (by norm_num)
  have h_derived_series_le := h.antitone_constant_q_pow_bounds (i := 0) (j := 44) (by norm_num)
  have h_div_le_self := h.antitone_constant_q_pow_bounds (i := 0) (j := 60) (by norm_num)
  rw [K.sequence_at_zero] at h_derived_series_le h_div_le_self
  have hunit : K.decaying_lambda 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam_constant + (K.decaying_lambda 60 + K.decaying_lambda 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.lam_constant := by
    nlinarith [h.lam_constant_at_least_one]
  refine ((global_locality_bound h hs hloc (div_nonneg h.normalized_squared_norm.1.le (h.Q_pow_positive 20).le)
    (mul_nonneg hm (h.pos_constant_q_pow_bounds_2 59).le) hg.step).shift_y (R.scaled_base_element q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem group_action_distance_bound_distance_bound_composition (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (hg : step_condition_diophantine_approximation_construction R q m) (g : exists_renaming_subgroup) (hoff : disagreement_probability_le (apply_function_to_family g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.scaled_base_element q m) (R.scaled_base_element q m) ≤ m * (3 * K.decaying_lambda 60) := by
  have h_trans_basis : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (R.Z ∘ Sum.inl) (node_weight_diophantine_approximation_construction K dep ∘ Sum.inl) 0 :=
    main_hypothesis_holds_multivariate_polynomial_homogeneous_3.1 R.Z (node_weight_diophantine_approximation_construction K dep) 0 R.indexed_family_indep ⟨Sum.inl, Sum.inl_injective⟩
  have weighted_monomial_function := (K.level_bound_and_transfer_existence h (Z' := R.Z ∘ Sum.inl) 1 h_trans_basis (fun α => (level_size_membership h _).2)
    (card_bound_Q15 h hs).2.1).2.1
  have hc := field_lower_bound_on_Q h
  have alg_hom_result := (R.lie_algebra_data.smul h g fun α => R.indexed_family_indep.1 (Sum.inl α)).decrease_index_under_perturbation h (i := 99) hoff
  have hy := (parameter_data_structure.representative_condition.approximation_distance_estimates h weighted_monomial_function alg_hom_result R.lie_algebra_data (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.decaying_lambda 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.ge_one_bounded (i := 60) le_rfl]
  exact (p_adic_group_action_dist_bound q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem distance_bound_under_constraints (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    distance_bound_diophantine_approximation_construction K q (R.scaled_base_element q m) := by
  have weighted_monomial_function := (K.level_bound_and_transfer_existence h (Z' := R.Z) 1 R.indexed_family_indep (fun α => (level_size_membership h α).2)
    (card_bound_Q15 h hs).1).2.1
  have hc := field_lower_bound_on_Q h
  have hy := (parameter_data_structure.representative_condition.approximation_distance_estimates h weighted_monomial_function R.lie_algebra_data_2 R.lie_algebra_data_2 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ norm_from_origin R.y₀.shift_by_neg_mean := by
    rw [← theory_with_continuous_lub.norm_map_distance_to_origin (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.scaled_J_constant := by linarith [hg.hi, h.good_seq_iterated_bound.1]
  have h_pos_le : K.decaying_lambda 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam_constant / 2 * K.J := by
    have h1 := h.antitone_constant_q_pow_bounds (i := 0) (j := 73) (by norm_num)
    have h2 := h.Q_pow_gap_exceeds_100 (i := 0) (j := 8) (by norm_num)
    rw [K.sequence_at_zero, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.lam_constant_positive]) h.j_positive.le
  unfold distance_bound_diophantine_approximation_construction approximation_data_diophantine_approximation_construction.scaled_base_element
  rw [theory_with_continuous_lub.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * norm_from_origin R.y₀.shift_by_neg_mean) = (m * Real.log (q : ℕ)) * norm_from_origin R.y₀.shift_by_neg_mean := by ring
    _ ≤ K.scaled_J_constant * (lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (full_weighted_coefficient K dep τ) 0 + K.decaying_lambda                                60) :=
        by
        gcongr
        · exact h.pos_constant_q_pow_bounds_3.le
        · linarith [(abs_le.1 hy).2]
    _ = K.scaled_J_constant * lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (full_weighted_coefficient K dep τ) 0 + K.decaying_lambda                                 73 *
        K.J := by
        rw [mul_add, K.sequence_shift_identity]
    _ ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J := by
        linarith [scaled_bilinear_form_bound h hs]

theorem ratio_mod_p (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    group_action_approximation.sieve_data_sieve_main_bounds K.level R.I (fun y => -bilinear_lipschitz_energy.dual_function d q (R.scaled_base_element q m) y)
      ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J) (K.decaying_lambda 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).atom_2 (R.scaled_base_element q m) = 0 := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.partial_sum_in_set A d q (R.scaled_base_element q m) hvol).2 K.level.degree_bound_formula_smooth_frame_approximation_height_bounds y z
      K.level.sum_abs_finset K.level.height_basic_properties_hold.box
      K.level.sum_abs_ge_one hy.1 hz.1 hy.2.1 hz.2.1
    have := log_quadratic_inequality K.level.height_basic_properties_hold.nonneg K.level.sum_abs_ge_one
    linarith [h.error_term_def]
  · obtain ⟨I', hdisj, h_aeval_eq_4⟩ := hg'
    have h_weyl_norm : disagreement_probability_le (apply_function_to_family g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show apply_function_to_family g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_4 hdisj.symm (R.depends_on_inl x)]
      exact (show disagreement_probability_le (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [disagreement_probability_le, probabilistic_independence_bounds.probability_x]).trans
        h.normalized_squared_norm.1.le
    have hd := hg.group_action_distance_bound_distance_bound_composition h hs g h_weyl_norm
    have e1 := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.galois_point_extension A d q g (g⁻¹ • R.scaled_base_element q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.lipschitz A d q (g⁻¹ • R.scaled_base_element q m) (R.scaled_base_element q m)
      ((A.degree_scalar_mult q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.scaled_base_element q m) (R.scaled_base_element q m) =
        dist (g • R.scaled_base_element q m) (R.scaled_base_element q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ norm_from_origin y.shift_by_neg_mean := dist_nonneg
    have m_ge_three : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.Q_pow_gap_exceeds_100 (i := 0) (j := 13) (by norm_num)
      have := h.q_pow_13_times_eq_J
      nlinarith [hg.hi, h.good_seq_iterated_bound.1, h.pos_constant_q_pow_bounds_3]
    have reduce_polynomial_identity_to_S : Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g⁻¹ • R.scaled_base_element q m) (R.scaled_base_element q m))
        ≤ K.decaying_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.scaled_base_element q m) (R.scaled_base_element q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * (m * (3 * K.decaying_lambda 60))) := by gcongr
        _ = K.decaying_lambda 60 * norm_from_origin y.shift_by_neg_mean * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.decaying_lambda 60 * norm_from_origin y.shift_by_neg_mean * K.J := by
          gcongr
          exact mul_nonneg (h.pos_constant_q_pow_bounds_2 60).le hn
        _ = K.decaying_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by ring
    change -bilinear_lipschitz_energy.dual_function d q (R.scaled_base_element q m) y - K.decaying_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean ≤
      -bilinear_lipschitz_energy.dual_function d q (R.scaled_base_element q m) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -bilinear_lipschitz_energy.dual_function d q (R.scaled_base_element q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.scaled_base_element q m) chain_of_boxes.o * norm_from_origin y.shift_by_neg_mean :=
          (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J * norm_from_origin y.shift_by_neg_mean :=
          mul_le_mul_of_nonneg_right (hg.distance_bound_under_constraints h hs) dist_nonneg

end step_condition_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
