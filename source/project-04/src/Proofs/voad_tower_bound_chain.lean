import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

theorem degree_comparison_bound (t2 : iterated_tower_bounds) {A : adelic_structure} (d : entropy_structure A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).atom_2 p = 0) {T T' : A.M.Sub Unit} (total_coeff_degree : d.deg T' = d.deg T) :
    product_over_j d q p T - Real.log (q : ℕ) * (√(valued_lattice.join_meet_val_diff T T') * dist p chain_of_boxes.o) ≤ product_over_j d q p T' := by
  have h := (t2 A d q p p hp hp).2.2.1 T T'
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 nonvanishing_log_representation
  rw [mul_sub] at hb
  simp only [product_over_j, total_coeff_degree]
  linarith

theorem log_q_sqrt_delta_bound {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n} (hN : K.parameter_constraints_scaled_element_existence) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.scaled_lambda 7 * K.J := by
  have hQ := hN.q_pow_pos 15
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have left_kernel_of_one_minus_eps := hN.j_positive
  have hl := hN.sieve_lambda_positive
  have z_sub_x_ne_zero : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_m_bound_2 := (hN.q_pow_pos 8).ne'
  have mul_le_scaled_4 := (hN.q_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg nonvanishing_log_representation hr0) (by positivity)
    _ = K.scaled_lambda 7 * K.J := by
        rw [growth_data_sorting_network_permutation_bounds.scaled_lambda, growth_data_sorting_network_permutation_bounds.lam, z_sub_x_ne_zero]
        field_simp

theorem upper_bound_main_implication_chain_2 (predicate_closed_under_iterate : polynomial_approximation_monotonicity) {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ) (hN : K.parameter_constraints_scaled_element_existence)
    (hS : valid_index_config K dep τ) {T T' : A.M.Sub Unit} {U : uniform_subvariety_family A n (dimension_parameters dep)}
    (h : a.growth_bounds_and_global_properties T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.growth_bounds_and_global_properties T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    valued_lattice.join_meet_val_diff T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (predicate_closed_under_iterate a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_div_le_self : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.q_pow_pos 32) (hN.q_pow_monotone (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 := hN.scaled_power_inequality_parameter_bounds_inequalities zero_le_one (by norm_num)
  have t_pow_bound : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.q_pow_pos 30) (hN.q_pow_monotone (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.q_pow_pos 32)).le
  linarith

theorem sum_bound_main_implication_chain_2 {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n} (hN : K.parameter_constraints_scaled_element_existence) :
    K.scaled_lambda 4 * K.J + K.scaled_lambda 7 * K.J + K.scaled_lambda 10 * K.J ≤ K.scaled_lambda 2 * K.J := by
  have h1 := hN.w_antitone (i := 4) (j := 7) (by norm_num)
  have h2 := hN.w_antitone (i := 7) (j := 10) (by norm_num)
  have h3 := hN.w_strict_shrink (i := 2) (j := 4) (by norm_num)
  have h4 := hN.w_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.scaled_lambda 4 + K.scaled_lambda 7 + K.scaled_lambda 10 ≤ K.scaled_lambda 2 by linarith) hN.j_positive.le
  rw [add_mul, add_mul] at h
  exact h

theorem instance_main_implication_chain_2 : implication_chain_o_main_implication_chain_2 := by
  intro trivial_opaque_structure_instance predicate_closed_under_iterate instance_transfer A d n ι _ _ K dep τ a hN hS V z x hz hx p_j_eq_two_false
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  set l := V.tag_of x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have lin_form_lower_bnd : -(K.scaled_lambda 4 * K.J) ≤ product_over_j d a.q a.Λ T₀ := V.kernel_trivial_on_subspace _ _ _ hb
  have h_good_seq_props : a.good_sequence_properties 0 := fun i => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := instance_transfer a hN hS V
  have house_one_le_one_house_function_and_theta_polynomials : ∀ T, witt_vector_main_existence A (a.mv 0) T = T := fun T => by
    rw [a.action_fixes_zero]
    exact A.act.one Unit T
  have h_intro_58 : A.sub_module_closure_inductive T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.twisted_step_bound 0 h_good_seq_props)).1.1
    rwa [house_one_le_one_house_function_and_theta_polynomials] at this
  have hinv : ∀ g : exists_renaming_subgroup, product_over_j d a.q (g • a.Λ) (witt_vector_main_existence A g T₀) = product_over_j d a.q a.Λ T₀ :=
    fun g => (trivial_opaque_structure_instance.exact.t1 A d a.q g a.Λ).2.1 T₀ h_intro_58
  have total_coeff_degree : ∀ g : exists_renaming_subgroup, d.deg (witt_vector_main_existence A g T₀) = d.deg T₀ := fun g => d.act g T₀ h_intro_58
  have hvol : ∀ g : exists_renaming_subgroup, (A.pl a.q).atom_2 (g • a.Λ) = 0 := fun g => (A.degree_scalar_mult a.q g a.Λ).1.trans a.atom_2
  have hsum := sum_bound_main_implication_chain_2 hN
  have left_kernel_of_one_minus_eps := hN.j_positive
  have w_pos_seven := hN.w_pos 7
  have h_e_le_e_pow_10 := hN.w_pos 10
  have mul_pos_kernel := mul_pos h_e_le_e_pow_10 left_kernel_of_one_minus_eps
  show -(K.scaled_lambda 2 * K.J) ≤ product_over_j d a.q (a.mv z • a.Λ) (witt_vector_main_existence A (a.mv x.y) T₀)
  rcases p_j_eq_two_false with hy | ⟨hy, hst⟩ | ⟨norm_nonneg_z, aeval_homogeneous_scaling_span_integrality_transcendence⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, house_one_le_one_house_function_and_theta_polynomials]
    have analytic_approx := (hv1 (a.mv z) z x.s x.t l hW (a.twisted_step_bound z hz)).2 hst
    have valuation_subring_integral_2 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.twisted_step_bound 0 h_good_seq_props)).2 hst
    rw [house_one_le_one_house_function_and_theta_polynomials] at valuation_subring_integral_2
    have hd : valued_lattice.join_meet_val_diff (witt_vector_main_existence A (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 := upper_bound_main_implication_chain_2 predicate_closed_under_iterate a hN hS analytic_approx valuation_subring_integral_2
    have hc := degree_comparison_bound trivial_opaque_structure_instance.exact.t2 d (hvol (a.mv z)) (T := witt_vector_main_existence A (a.mv z) T₀) (T' := T₀)
      (total_coeff_degree (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) chain_of_boxes.o = dist a.Λ chain_of_boxes.o := by
      calc dist (a.mv z • a.Λ) chain_of_boxes.o = dist (a.mv z • a.Λ) (a.mv z • (chain_of_boxes.o : A.X a.q)) := by
            rw [(A.degree_scalar_mult a.q (a.mv z) chain_of_boxes.o).2]
        _ = dist a.Λ chain_of_boxes.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) chain_of_boxes.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.realized_L_lipschitz
    have hm : Real.log (a.q : ℕ) * (√(valued_lattice.join_meet_val_diff (witt_vector_main_existence A (a.mv z) T₀) T₀) * dist (a.mv z • a.Λ) chain_of_boxes.o) ≤
        K.scaled_lambda 7 * K.J := log_q_sqrt_delta_bound hN hd dist_nonneg hlip
    have hc' : product_over_j d a.q a.Λ T₀ - Real.log (a.q : ℕ) * (√(valued_lattice.join_meet_val_diff (witt_vector_main_existence A (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) chain_of_boxes.o) ≤ product_over_j d a.q (a.mv z • a.Λ) T₀ := hc
    clear hv1 analytic_approx valuation_subring_integral_2 hc hlip hdist hinv total_coeff_degree hvol house_one_le_one_house_function_and_theta_polynomials h_intro_58
    linarith
  · rw [norm_nonneg_z, a.action_fixes_zero, one_smul]
    obtain ⟨h, h_div_case, hoff⟩ := a.small x.y aeval_homogeneous_scaling_span_integrality_transcendence
    have height_product_bound := (hv1 h x.y x.s x.t l hW hoff).1
    have h_threshold_le_t := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.twisted_step_bound x.y hxa)).1
    have hd : valued_lattice.join_meet_val_diff (witt_vector_main_existence A h T₀) (witt_vector_main_existence A (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      upper_bound_main_implication_chain_2 predicate_closed_under_iterate a hN hS height_product_bound h_threshold_le_t
    have hc := degree_comparison_bound trivial_opaque_structure_instance.exact.t2 d a.atom_2 (T := witt_vector_main_existence A h T₀) (T' := witt_vector_main_existence A (a.mv x.y) T₀)
      ((total_coeff_degree (a.mv x.y)).trans (total_coeff_degree h).symm)
    have hm := log_q_sqrt_delta_bound hN hd dist_nonneg a.realized_L_lipschitz
    have homogeneous_component_preserved_under_move := (trivial_opaque_structure_instance.exact.t2 A d a.q a.Λ (h • a.Λ) a.atom_2 (hvol h)).1 (witt_vector_main_existence A h T₀)
    rw [hinv, dist_comm] at homogeneous_component_preserved_under_move
    have alg_hom_result := (abs_le.1 homogeneous_component_preserved_under_move).1
    clear hv1 height_product_bound h_threshold_le_t hoff hinv total_coeff_degree hvol house_one_le_one_house_function_and_theta_polynomials h_intro_58 homogeneous_component_preserved_under_move
    linarith

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
