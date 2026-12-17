import Proofs.diophantine_evaluation_bounds
import Proofs.hypothesis_bundle_consequences

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem degree_of_transformed_subunit_bounded (A : adelic_structure) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ 1 := by
  have hm := (A.pl q).sub_unit_has_trivial_valuation
  refine (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 hm (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)).trans ((sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _)).1 ?_)
  exact (step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm)

private theorem phi_difference_bound_via_distance {A : adelic_structure} (d : entropy_structure A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).atom_2 p = 0) {T T' : A.M.Sub Unit} (total_coeff_degree : d.deg T' = d.deg T) :
    bilinear_lipschitz_energy.phi_function d q p T - Real.log (q : ℕ) * (√(valued_lattice.join_meet_val_diff T T') * dist p chain_of_boxes.o) ≤
        bilinear_lipschitz_energy.phi_function d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((bilinear_lipschitz_energy.all_hypotheses_bundle_holds.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [bilinear_lipschitz_energy.phi_function, total_coeff_degree]
  linarith

private theorem log_q_sqrt_delta_r_bound {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}
    (h : K.parameter_constraints_decaying_lambda_parameters) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.decaying_lambda 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.Q_pow_positive 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J) :=
        mul_le_mul hs hr (mul_nonneg nonvanishing_log_representation hr0) (by positivity)
    _ = K.decaying_lambda 7 * K.J := by
        rw [K.sequence_formula, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem subunit_pair_distance_bound {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : construction_data_diophantine_approximation_construction K dep τ} (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {T T' : A.M.Sub Unit}
    {U : sub_unit_condition A n (is_norm_on_R2 dep)} (hT : a.bounded_approximation_property_step_approximation_galois T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.bounded_approximation_property_step_approximation_galois T' U (1 / (K.Q : ℝ) ^ 32) 3) : valued_lattice.join_meet_val_diff T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.Q_pow_gap_exceeds_100_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_div_le_self : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.Q_pow_positive 32) (h.Q_pow_monotone (by norm_num))
  have t_pow_bound := h.div_Q_pow_anti_le zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.distance_triangle_inequality_step_approximation_galois h hs hT' hc]

namespace construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : construction_data_diophantine_approximation_construction K dep τ}
  (V : a.representation_data_step_approximation_galois)

theorem eval_upper_bound_prime_approximation_evaluation (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (z : ι → ℤ)
    (x : boolean_formula (G.step_data_module_map_teichmuller dep (ι → ℤ))) (hz : a.valid_params_structure z) (hx : x.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois)
    (hw : expression_node_count x ≤ K.Q) : a.phi_function z (x.eval V.sub_from) ≤ K.decaying_lambda 2 * K.J := by
  obtain ⟨h_intro_18, total_coeff_degree, h_total_coeff⟩ := V.eval_of_support_subset h hs x hx hw
  set T := x.eval V.sub_from
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T
  have hy : K.Q_power_good_point y := (parameter_data_structure.truncation_and_sum_have_property h 1 h_intro_18 total_coeff_degree h.rho_at_least_one
    ((parameter_data_structure.zero_has_small_height_zero h).mono h zero_le_one)).1
  have h_approx_cond : group_action_approximation.uniform_approx_condition K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine inverse_group_action_preserves_bound K.level a.indexed_family_indep.1 (a.move_image_compatibility z hz) ?_
    refine group_action_approximation.monotone_in_e_antitone_p_m_from_bundle hypotheses_bundle_holds K.level a.frame y _ _ _ _ _ _ (h_total_coeff 1)
      (by norm_num) (by linarith [h.normalized_squared_norm.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.Q_pow_monotone (by norm_num)) h.lattice_mu_nonneg
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) h_approx_cond
  have hΛ : (A.pl a.q).atom_2 (g • a.Λ) = 0 := (A.degree_scalar_mult a.q g a.Λ).1.trans a.atom_2
  have h_matrix_identity_2 := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.galois_point_extension A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (g⁻¹ • y) = y from smul_inv_smul g y,
    (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.partial_sum_in_set A d a.q _ hΛ).1] at h_matrix_identity_2
  have hn : norm_from_origin (g⁻¹ • y).shift_by_neg_mean ≤ 1 := by
    rw [parameter_data_structure.norm_invariant_under_group_action_decaying_lambda_parameters g⁻¹ hy.1, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure]
    simpa using degree_of_transformed_subunit_bounded A a.q T
  have left_kernel_of_one_minus_eps := h.j_positive
  have e₁ : K.decaying_lambda 10 * K.J * norm_from_origin (g⁻¹ • y).shift_by_neg_mean ≤ K.decaying_lambda 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.pos_constant_q_pow_bounds_2 10) left_kernel_of_one_minus_eps).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam_constant * K.J * (1 / (K.Q : ℝ) ^ 15) = K.decaying_lambda 4 * K.J := by
    have := (h.Q_pow_positive 4).ne'
    rw [K.sequence_formula, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.decaying_lambda 10 + K.decaying_lambda 4 + K.decaying_lambda 40 ≤ K.decaying_lambda 2 := by
    linarith [h.antitone_constant_q_pow_bounds (i := 4) (j := 10) (by norm_num),
      h.antitone_constant_q_pow_bounds (i := 4) (j := 40) (by norm_num),
      h.gap_exceeds_100 (i := 2) (j := 4) (by norm_num), h.pos_constant_q_pow_bounds_2 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ left_kernel_of_one_minus_eps.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at h_matrix_identity_2
  change bilinear_lipschitz_energy.phi_function d a.q (g • a.Λ) T ≤ _
  linarith

theorem eval_lower_bound_prime_approximation_evaluation (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (z : ι → ℤ) (x : G.step_data_module_map_teichmuller dep (ι → ℤ)) (hz : a.valid_params_structure z) (hx : a.valid_pair_condition_step_approximation_galois x)
    (p_j_eq_two_false : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ divisible_decomposition K a.q a.index_to_nat x.y)) :
    -(K.decaying_lambda 2 * K.J) ≤ a.phi_function z (V.sub_from x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have lin_form_lower_bnd : -(K.decaying_lambda 4 * K.J) ≤ bilinear_lipschitz_energy.phi_function d a.q a.Λ T₀ := V.h_scale_bound _ _ _
      hW.1
  have h_good_seq_props : a.valid_params_structure 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have house_one_le_one_house_function_and_theta_polynomials : ∀ T, bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A (a.move 0) T = T := fun T => by
    rw [a.move_zero_eq_zero]
    exact A.act.one Unit T
  have pred_trace := V.step_approximation_combined h hs
  have valuation_subring_integral_2 := pred_trace (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.move_image_compatibility 0 h_good_seq_props)
  simp only [house_one_le_one_house_function_and_theta_polynomials] at valuation_subring_integral_2
  have hinv : ∀ g : exists_renaming_subgroup, bilinear_lipschitz_energy.phi_function d a.q (g • a.Λ) (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g T₀) =
      bilinear_lipschitz_energy.phi_function d a.q a.Λ T₀ :=
    fun g => (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.galois_point_extension A d a.q g a.Λ).2.1 T₀ valuation_subring_integral_2.1.1
  have total_coeff_degree : ∀ g : exists_renaming_subgroup, d.deg (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ valuation_subring_integral_2.1.1
  have left_kernel_of_one_minus_eps := h.j_positive
  have hsum : K.decaying_lambda 4 + K.decaying_lambda 7 + K.decaying_lambda 10 ≤ K.decaying_lambda 2 := by
    linarith [h.antitone_constant_q_pow_bounds (i := 4) (j := 7) (by norm_num),
      h.antitone_constant_q_pow_bounds (i := 4) (j := 10) (by norm_num),
      h.gap_exceeds_100 (i := 2) (j := 4) (by norm_num), h.pos_constant_q_pow_bounds_2 4]
  have h_mul_le_mul_11 := mul_le_mul_of_nonneg_right hsum left_kernel_of_one_minus_eps.le
  have h7 := mul_pos (h.pos_constant_q_pow_bounds_2 7) left_kernel_of_one_minus_eps
  have eval_sum_result := mul_pos (h.pos_constant_q_pow_bounds_2 10) left_kernel_of_one_minus_eps
  change -(K.decaying_lambda 2 * K.J) ≤ bilinear_lipschitz_energy.phi_function d a.q (a.move z • a.Λ)
      (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A (a.move x.y) T₀)
  rcases p_j_eq_two_false with hy | ⟨hy, hst⟩ | ⟨norm_nonneg_z, aeval_homogeneous_scaling_span_integrality_transcendence⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, house_one_le_one_house_function_and_theta_polynomials]
    have hd := subunit_pair_distance_bound h hs ((pred_trace (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.move_image_compatibility z hz)).2 hst) (valuation_subring_integral_2.2 hst)
    have hc := phi_difference_bound_via_distance d ((A.degree_scalar_mult a.q (a.move z) a.Λ).1.trans a.atom_2)
      (total_coeff_degree (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) chain_of_boxes.o = dist a.Λ chain_of_boxes.o := by
      calc dist (a.move z • a.Λ) chain_of_boxes.o
          = dist (a.move z • a.Λ) (a.move z • (chain_of_boxes.o : A.X a.q)) := by
            rw [(A.degree_scalar_mult a.q (a.move z) chain_of_boxes.o).2]
        _ = dist a.Λ chain_of_boxes.o := dist_smul _ _ _
    have hm := log_q_sqrt_delta_r_bound h hd (r := dist (a.move z • a.Λ) chain_of_boxes.o) dist_nonneg
      (by rw [hdist]; exact a.realized_L_lipschitz)
    linarith
  · rw [norm_nonneg_z, a.move_zero_eq_zero, one_smul]
    obtain ⟨g, hg_exists, hoff⟩ := a.small x.y aeval_homogeneous_scaling_span_integrality_transcendence
    have hd := subunit_pair_distance_bound h hs (pred_trace g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (pred_trace (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.move_image_compatibility x.y hxa)).1
    have hc := phi_difference_bound_via_distance d a.atom_2 ((total_coeff_degree (a.move x.y)).trans (total_coeff_degree g).symm)
    have hm := log_q_sqrt_delta_r_bound h hd (r := dist a.Λ chain_of_boxes.o) dist_nonneg a.realized_L_lipschitz
    have homogeneous_component_preserved_under_move := (abs_le.1 ((bilinear_lipschitz_energy.all_hypotheses_bundle_holds.lipschitz A d a.q a.Λ (g • a.Λ) a.atom_2
      ((A.degree_scalar_mult a.q g a.Λ).1.trans a.atom_2)).1 (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g T₀))).1
    rw [hinv, dist_comm] at homogeneous_component_preserved_under_move
    linarith

end construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois

end multivariate_polynomial_homogeneous.scale_params
