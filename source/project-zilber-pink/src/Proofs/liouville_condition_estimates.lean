import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)
open bounded_height_framework.G (partition_block seminorm_structure)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem relation_bounded (A : masking_structure) (S T : A.M.Sub Unit) :
    0 ≤ valued_lattice.rel S T ∧ valued_lattice.rel S T ≤ 1 := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  refine ⟨sub_nonneg.2 (valued_lattice.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _)).trans ((step_function_structure_entropy_decomposition_determinant.val_le_diameter _).trans_eq hm)

private theorem weight_of_sub_unit_le_one (A : masking_structure) (T : A.M.Sub Unit) : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ≤ 1 := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have h₁ := step_function_structure_entropy_decomposition_determinant.le_R hm (step_function_structure_entropy_decomposition_determinant.lift_equiv T)
  have h₂ : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T) ^ 2 ≤ 1 :=
    (step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_diameter T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_3 _)).1 h₂)

private theorem coefficient_inequality_for_K {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) :
    4 + 2 * (K.scaled_lambda 3 * K.J) + 2 * (K.scaled_lambda 10 * K.J) + K.scaled_lambda 10 * K.J +
      K.J * (2 * K.scaled_lambda 60 + 1 + 2 * K.scaled_lambda 10) + 2 * K.scaled_lambda 4 * K.J ≤ K.scaled_lambda 2 * K.J := by
  have left_kernel_of_one_minus_eps := hK.j_at_least_one
  have h_div_le_self := hK.w_ge_one_bounded (i := 60) (by norm_num)
  have a₁ := hK.w_strict_shrink (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.w_strict_shrink (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.w_strict_shrink (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.w_strict_shrink (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.scaled_lambda 3 + 2 * K.scaled_lambda 4 + 5 * K.scaled_lambda 10 + 7 * K.scaled_lambda 60 ≤ K.scaled_lambda 2 := by
    linarith [hK.w_pos 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans left_kernel_of_one_minus_eps)
  have H_product_rule := mul_nonneg (sub_nonneg.2 h_div_le_self) (zero_le_one.trans left_kernel_of_one_minus_eps)
  nlinarith

private theorem condition_one_implies_condition_two {A : masking_structure} {n : ℕ} {ι : Type} {K : growth_data_sorting_network_permutation_bounds A n} {q : Nat.Primes} {algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : coefficient_growth_bound_sieve_bilinear_intersection_axioms K q algebraic_structure_data_centralizer_adjoin_approximation 1 z) : coefficient_growth_bound_sieve_bilinear_intersection_axioms K q algebraic_structure_data_centralizer_adjoin_approximation 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem liouville_condition_a_holds : liouville_implication_chain := by
  intro filtration_from_base prop_d_main_chain prop_e_bilinear implies_approximation h_sieve_axioms prop_i_approx_dist two_t_t2_pow_t chain_k chain_two corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz intro_2 hω h_gamma_cond hx hx' log_height_upper_bound_height_bounds_and_monotonicity h_eq_identity h_k_g_snd
  obtain ⟨p, h_prime_4, h_third_component_8, h_p_exists_3⟩ := intro_2
  have j_squared_eq_neg_one : 0 ≤ K.J := hK.j_positive.le
  set ω' : partition_block dep → ℝ≥0 := fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)
  obtain ⟨y', log_dist_bound, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have h_node_count_bound_2 : expression_node_count x ≤ K.Q := le_trans (Nat.le_add_right _ _) log_height_upper_bound_height_bounds_and_monotonicity
  have term_qfjqhe : expression_node_count x' ≤ K.Q := le_trans (Nat.le_add_left _ _) log_height_upper_bound_height_bounds_and_monotonicity
  have h_tau_3 := (chain_k a hK hS V x hx h_node_count_bound_2).1
  have zero_locus_subset := (chain_k a hK hS V x' hx' term_qfjqhe).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have h_seminorm := prop_d_main_chain K hK a.F (K.row_at_label (seminorm_structure dep))
  have mono_scaled := h_seminorm.mono _ _ _ (K.scaled_lambda 50) _ 10 _ (K.Q ^ 10) hrep (hK.w_antitone (by norm_num))
    (by norm_num) (hK.q_pow_ge_one_nat 10)
  have ball_bounded_prop := h_third_component_8 _ mono_scaled
  have h_cast_ne_zero : ∀ T, A.epsilon_lift a.q a.Λ T + K.J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of (V.x 0 ω').is_rat_of - K.scaled_lambda 10 * K.J ≤
      A.epsilon_lift a.q p T := by
    intro T
    have hΛ := K.S.f_prime_additive.twist.ind a.q a.Λ T 1 a.atom_2
    have hp := K.S.f_prime_additive.twist.ind a.q p T 1 h_prime_4
    simp only [masking_structure.dual_weighted_def, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := ball_bounded_prop.2 (step_function_structure_entropy_decomposition_determinant.lift_equiv T)
    have hn := mul_le_mul_of_nonneg_left (weight_of_sub_unit_le_one A T)
      (mul_nonneg (hK.w_pos 10).le j_squared_eq_neg_one)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.epsilon_lift a.q p T ≤ K.J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of (V.x 0 ω').is_rat_of + K.scaled_lambda 3 * K.J := by
    rintro T (rfl | rfl)
    · exact chain_two a hK hS V ω p (x ⊔ x') hω h_prime_4 h_third_component_8 ⟨hx, hx'⟩ log_height_upper_bound_height_bounds_and_monotonicity
    · exact chain_two a hK hS V ω p (x ⊓ x') hω h_prime_4 h_third_component_8 ⟨hx, hx'⟩ log_height_upper_bound_height_bounds_and_monotonicity
  have h_surjective_family := h_p_exists_3 z hz h_gamma_cond
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.scaled_lambda 60 + 1 := by
    obtain ⟨h_w_nonneg, -, -, pullback_pos_def_instance, -⟩ := (prop_e_bilinear K).2 dep z 0
    rw [zero_add, h_w_nonneg] at pullback_pos_def_instance
    have hoff : bounded_prime_predicate (transformed_process (a.mv z) a.F) (primrec_fst_of_tuple (lift_z_with_pair K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.twisted_step_bound z (condition_one_implies_condition_two hz)
    have h₁ := h_seminorm.carry a.F (lift_z_with_pair K dep z) (evaluate_z_on_dep K dep z) (a.mv z) _ _ _ 99 1 1 a.indexed_family_indep.1 hoff
      pullback_pos_def_instance hrep
    have h₃ : K.lie_algebra_data a.F (K.row_at_label (seminorm_structure dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.scaled_lambda 60) 99 1 := by
      have := implies_approximation K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, h_w_nonneg] at this
    have weighted_monomial_function := ((h_sieve_axioms K hK).2 a.F a.canonical_lift_to_function a.indexed_family_indep
      (filtration_from_base K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have lam_ge_hundred := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at lam_ge_hundred
      omega
    have hd := prop_i_approx_dist K hK a.F _ _ _ _ _ _ _ 99 100 1 1 weighted_monomial_function h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_pos_zero_two := (V.holds_for_small_eta 0 ω' γ).2
  have h_eval_inf : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.tag_of 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.tag_of 0 ω' γ : ℤ) : ℝ) := by
      simp only [main_data_bundle.auxiliary_structure_auxiliary_submodule_constructions.val, a.action_fixes_zero]
      exact A.multiplicative_action_instance.one Unit _
    rw [← e]
    exact h_k_g_snd
  have hIB := two_t_t2_pow_t K.S.c₀ K.J ((V.tag_of 0 ω' γ : ℤ) : ℝ) (K.scaled_lambda 3 * K.J) (K.scaled_lambda 10 * K.J)
    (K.scaled_lambda 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.f_prime_additive.twist h_tau_3 zero_locus_subset h_prime_4 j_squared_eq_neg_one h_eval_inf (hsub _ h_eq_identity) heU h_cast_ne_zero h_surjective_family
  obtain ⟨hr0, hr1⟩ := relation_bounded A (x.eval V.val) (x'.eval V.val)
  have has_fderiv_at : a.evaluated_function 0 (x'.eval V.val) = A.epsilon_lift a.q a.Λ (x'.eval V.val) := by
    simp [main_data_bundle.evaluated_function, a.action_fixes_zero]
  have relation_val_eq : a.evaluated_function z (x.eval V.val) = A.epsilon_lift a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.tag_of 0 ω' γ : ℤ) : ℝ) * valued_lattice.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * valued_lattice.rel (x.eval V.val) (x'.eval V.val) + 2 * K.scaled_lambda 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pos_zero_two j_squared_eq_neg_one) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.w_pos 4).le) j_squared_eq_neg_one) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left log_dist_bound (by norm_num : (0 : ℝ) ≤ 2))) j_squared_eq_neg_one
  have hE := coefficient_inequality_for_K hK
  rw [has_fderiv_at, relation_val_eq]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
