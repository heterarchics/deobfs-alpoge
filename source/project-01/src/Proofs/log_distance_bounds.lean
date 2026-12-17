import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (nontrivial_weight_pair)
open bounded_height_framework_2.G (partition_block dimension_parameters)

private theorem degree_comparison_bound {A : masking_structure} {c : ℝ} (hL : entropy_admissibility A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.prime_subgroup q).atom_2 p = 0) {T T' : A.M.Sub Unit} (total_coeff_degree : A.degree_2 T' = A.degree_2 T) :
    A.local_height q p T - Real.log (q : ℕ) * (√(valued_lattice.discr_abs_ge_one T T') * dist p chain_of_boxes.o) ≤ A.local_height q p T' := by
  have h := (hL.twist.realized_L_lipschitz q p p hp hp).2.2 T T'
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 nonvanishing_log_representation
  rw [mul_sub] at hb
  simp only [masking_structure.local_height, total_coeff_degree]
  linarith

private theorem scaled_log_inequality {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hN : K.parameter_constraints_scaled_element_existence) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.scaled_lambda 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.q_pow_pos 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have z_sub_x_ne_zero : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_m_bound_3 := (hN.q_pow_pos 8).ne'
  have mul_le_scaled_4 := (hN.q_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg nonvanishing_log_representation hr0) (by have := hN.q_pow_pos 15; positivity)
    _ = K.scaled_lambda 7 * K.J := by
        rw [growth_data_sorting_network_permutation_bounds.scaled_lambda, growth_data_sorting_network_permutation_bounds.lam, z_sub_x_ne_zero]
        field_simp

private theorem upper_bound_main_implication_chain_2 (iterated_power_tower_bounded_height_finiteness : finite_evaluation_and_pair_bound) {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ) (hN : K.parameter_constraints_scaled_element_existence)
    (hS : monomial_kind K dep τ) {T T' : A.M.Sub Unit} {U : uniform_submodule_family K dep}
    (h : a.growth_bounds_and_global_properties T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.growth_bounds_and_global_properties T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    valued_lattice.discr_abs_ge_one T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (iterated_power_tower_bounded_height_finiteness a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_div_le_self : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.q_pow_pos 32) (hN.q_pow_monotone (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.scaled_power_inequality_parameter_bounds_inequalities zero_le_one (by norm_num)
  have t_pow_bound : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.q_pow_pos 30) (hN.q_pow_monotone (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.q_pow_pos 32)).le
  linarith

private theorem sum_bound_main_implication_chain_2 {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hN : K.parameter_constraints_scaled_element_existence) :
    K.scaled_lambda 4 * K.J + K.scaled_lambda 7 * K.J + K.scaled_lambda 10 * K.J ≤ K.scaled_lambda 2 * K.J := by
  have h1 := hN.w_antitone (i := 4) (j := 7) (by norm_num)
  have h2 := hN.w_antitone (i := 7) (j := 10) (by norm_num)
  have h3 := hN.w_strict_shrink (i := 2) (j := 4) (by norm_num)
  have h4 := hN.w_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.scaled_lambda 4 + K.scaled_lambda 7 + K.scaled_lambda 10 ≤ K.scaled_lambda 2 by linarith)
    hN.j_positive.le
  rw [add_mul, add_mul] at h
  exact h

theorem main_result_100 : implication_chain_o_sieve_bilinear_intersection_axioms := by
  intro _ iterated_power_tower_bounded_height_finiteness commute_with_ring_hom A n ι _ _ K dep τ a hN hS V z x hz hx p_j_eq_two_false
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.f_is_additive
  set l := V.tag_of x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have lin_form_lower_bnd : -(K.scaled_lambda 4 * K.J) ≤ A.local_height a.q a.Λ T₀ := V.kernel_trivial_on_subspace _ _ _ hb
  have hadm : ∀ w, a.good_sequence_properties w → coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.matrix_weighted_bound_property 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.matrix_weighted_bound_property l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_good_seq_props : a.good_sequence_properties 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := commute_with_ring_hom a hN hS V
  have house_one_le_one_house_function_and_theta_polynomials : ∀ T, A.act_on_subgroup (a.mv 0) T = T := fun T => by
    rw [a.action_fixes_zero]
    exact A.H_det_one.one Unit T
  have h_intro_93 : A.sub_module_closure_inductive T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.twisted_step_bound 0 (hadm 0 h_good_seq_props))).1.1
    rwa [house_one_le_one_house_function_and_theta_polynomials] at this
  have hinv : ∀ g : exists_renaming_subgroup, A.local_height a.q (g • a.Λ) (A.act_on_subgroup g T₀) = A.local_height a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_intro_93
  have total_coeff_degree : ∀ g : exists_renaming_subgroup, A.degree_2 (A.act_on_subgroup g T₀) = A.degree_2 T₀ := fun g => A.invariant_under_action_lattice_configuration_box_element g h_intro_93
  have hvol : ∀ g : exists_renaming_subgroup, (A.prime_subgroup a.q).atom_2 (g • a.Λ) = 0 :=
    fun g => (A.degree_scalar_mult a.q g a.Λ).1.trans a.atom_2
  have hsum := sum_bound_main_implication_chain_2 hN
  have left_kernel_of_one_minus_eps := hN.j_positive
  have w_pos_seven := hN.w_pos 7
  have h_e_le_e_pow_10 := hN.w_pos 10
  have mul_pos_kernel := mul_pos h_e_le_e_pow_10 left_kernel_of_one_minus_eps
  change -(K.scaled_lambda 2 * K.J) ≤ A.local_height a.q (a.mv z • a.Λ) (A.act_on_subgroup (a.mv x.y) T₀)
  rcases p_j_eq_two_false with hy | ⟨hy, hst⟩ | ⟨norm_nonneg_z, eval_homogeneous_scaling_integral_nullstellensatz⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, house_one_le_one_house_function_and_theta_polynomials]
    have analytic_approx_2 := (hv1 (a.mv z) z x.s x.t l hW (a.twisted_step_bound z (hadm z hz))).2 hst
    have valuation_subring_integral := (hv1 (a.mv 0) 0 x.s x.t l hW (a.twisted_step_bound 0 (hadm 0 h_good_seq_props))).2 hst
    rw [house_one_le_one_house_function_and_theta_polynomials] at valuation_subring_integral
    have hd : valued_lattice.discr_abs_ge_one (A.act_on_subgroup (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      upper_bound_main_implication_chain_2 iterated_power_tower_bounded_height_finiteness a hN hS analytic_approx_2 valuation_subring_integral
    have hc := degree_comparison_bound hL (hvol (a.mv z)) (T := A.act_on_subgroup (a.mv z) T₀) (T' := T₀)
      (total_coeff_degree (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) chain_of_boxes.o = dist a.Λ chain_of_boxes.o := by
      calc dist (a.mv z • a.Λ) chain_of_boxes.o = dist (a.mv z • a.Λ) (a.mv z • (chain_of_boxes.o : A.X a.q)) := by
            rw [(A.degree_scalar_mult a.q (a.mv z) chain_of_boxes.o).2]
        _ = dist a.Λ chain_of_boxes.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) chain_of_boxes.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.realized_L_lipschitz
    have hm : Real.log (a.q : ℕ) * (√(valued_lattice.discr_abs_ge_one (A.act_on_subgroup (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) chain_of_boxes.o) ≤ K.scaled_lambda 7 * K.J := scaled_log_inequality hN hd dist_nonneg hlip
    clear hv1 analytic_approx_2 valuation_subring_integral hlip hdist hinv total_coeff_degree hvol house_one_le_one_house_function_and_theta_polynomials h_intro_93
    linarith
  · rw [norm_nonneg_z, a.action_fixes_zero, one_smul]
    obtain ⟨h, h_div_case, hoff⟩ := a.small x.y eval_homogeneous_scaling_integral_nullstellensatz
    have height_product_bound := (hv1 h x.y x.s x.t l hW hoff).1
    have h_threshold_le_t := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.twisted_step_bound x.y (hadm _ hxa))).1
    have hd : valued_lattice.discr_abs_ge_one (A.act_on_subgroup h T₀) (A.act_on_subgroup (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      upper_bound_main_implication_chain_2 iterated_power_tower_bounded_height_finiteness a hN hS height_product_bound h_threshold_le_t
    have hc := degree_comparison_bound hL a.atom_2 (T := A.act_on_subgroup h T₀) (T' := A.act_on_subgroup (a.mv x.y) T₀)
      ((total_coeff_degree (a.mv x.y)).trans (total_coeff_degree h).symm)
    have hm := scaled_log_inequality hN hd dist_nonneg a.realized_L_lipschitz
    have homogeneous_component_preserved_under_move := (hL.twist.realized_L_lipschitz a.q a.Λ (h • a.Λ) a.atom_2 (hvol h)).1 (A.act_on_subgroup h T₀)
    rw [hinv, dist_comm] at homogeneous_component_preserved_under_move
    have alg_hom_result := (abs_le.1 homogeneous_component_preserved_under_move).1
    clear hv1 height_product_bound h_threshold_le_t hoff hinv total_coeff_degree hvol house_one_le_one_house_function_and_theta_polynomials h_intro_93 homogeneous_component_preserved_under_move
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
