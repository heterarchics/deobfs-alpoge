import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences
open bounded_height_framework_2.G (partition_block dimension_parameters)
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem relation_bounded (A : adelic_structure) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ valued_lattice.rel S T ∧ valued_lattice.rel S T ≤ 1 := by
  have hm := (A.pl q).sub_unit_has_trivial_valuation
  refine ⟨sub_nonneg.2 (valued_lattice.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (step_function_structure_entropy_decomposition_determinant.padic_val_nonneg_from_norm_bound _)).trans ((step_function_structure_entropy_decomposition_determinant.val_le_top _).trans_eq hm)

private theorem weight_of_sub_unit_le_one (A : adelic_structure) (q : Nat.Primes) (T : A.M.Sub Unit) :
    hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean ≤ 1 := by
  have hm := (A.pl q).sub_unit_has_trivial_valuation
  have h₁ := step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)
  have h₂ : hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ^ 2 ≤ 1 := (step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (sup_det_nonneg _)).1 h₂)

private theorem coefficient_inequality_for_K {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n} (hK : K.parameter_constraints_scaled_element_existence) :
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

theorem liouville_condition_a_holds : liouville_implication_chain := by
  intro trivial_opaque_structure_instance filtration_from_base prop_d_main_chain implies_approximation prop_a_implies_approximation prop_i_approx_dist two_t_t2_pow_t chain_k chain_two corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz intro_4 hω h_gamma_cond hx hx' log_height_upper_bound_height_bounds_and_monotonicity h_eq_identity h_k_g_snd
  obtain ⟨p, h_prime_4, h_third_component_12, h_p_exists_4⟩ := intro_4
  have j_squared_eq_neg_one : 0 ≤ K.J := hK.j_positive.le
  obtain ⟨y', log_dist_bound, hsub⟩ := corner a hK hS V (fun β => ω (G.partition_block.fst_2 β)) (fun β => hω _)
  have h_node_count_bound_2 : expression_node_count x ≤ K.Q := le_trans (Nat.le_add_right _ _) log_height_upper_bound_height_bounds_and_monotonicity
  have term_bvknrs : expression_node_count x' ≤ K.Q := le_trans (Nat.le_add_left _ _) log_height_upper_bound_height_bounds_and_monotonicity
  have h_tau_3 := (chain_k a hK hS V x hx h_node_count_bound_2).1
  have zero_locus_subset := (chain_k a hK hS V x' hx' term_bvknrs).1
  have hrep := (V.rep 0 (fun β => ω (G.partition_block.fst_2 β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have h_seminorm := prop_d_main_chain K hK (dimension_parameters dep)
  have mono_scaled := h_seminorm.mono a.F _ _ _ (K.scaled_lambda 50) _ 10 _ (K.Q ^ 10) hrep (hK.w_antitone (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.q_pow_ge_one_nat 10)
  have ball_bounded_prop := h_third_component_12 _ mono_scaled
  have h_cast_ne_zero : ∀ T, local_height d a.q a.Λ T + K.J * inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean (V.x 0 fun β => ω (G.partition_block.fst_2 β)).shift_by_neg_mean -
      K.scaled_lambda 10 * K.J ≤ local_height d a.q p T := by
    intro T
    have hΛ := (trivial_opaque_structure_instance.exact.bound_on_bind_one_pow_height_bound_parameters A d a.q a.Λ a.atom_2).1 T 1
    have hp := (trivial_opaque_structure_instance.exact.bound_on_bind_one_pow_height_bound_parameters A d a.q p h_prime_4).1 T 1
    simp only [dual_weighted_def, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := ball_bounded_prop.2 (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)
    have hn := mul_le_mul_of_nonneg_left (weight_of_sub_unit_le_one A a.q T)
      (mul_nonneg (hK.w_pos 10).le j_squared_eq_neg_one)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      local_height d a.q p T ≤ K.J * inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean (V.x 0 fun β => ω (G.partition_block.fst_2 β)).shift_by_neg_mean + K.scaled_lambda 3 * K.J := by
    rintro T (rfl | rfl)
    · exact chain_two a hK hS V ω p (x ⊔ x') hω h_prime_4 h_third_component_12 ⟨hx, hx'⟩ log_height_upper_bound_height_bounds_and_monotonicity
    · exact chain_two a hK hS V ω p (x ⊓ x') hω h_prime_4 h_third_component_12 ⟨hx, hx'⟩ log_height_upper_bound_height_bounds_and_monotonicity
  have h_surjective_family := h_p_exists_4 z hz h_gamma_cond
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.partition_block.fst_2 β)) (V.x 0 fun β => ω (G.partition_block.fst_2 β)) ≤
      2 * K.scaled_lambda 60 + 1 := by
    have h₁ := h_seminorm.mv a.F _ _ _ _ _ (a.mv z) a.indexed_family_indep.1 hrep
    have h₂ := h_seminorm.off _ (G.adjugate_matrix_from_b dep z a.F) _ _ _ 99 _ (a.twisted_step_bound z hz) h₁
    have h₃ : K.circuit_decomposition_def a.F (G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) (a.mv z • V.x 0 fun β => ω (G.partition_block.fst_2 β))
        (K.scaled_lambda 60) 99 1 := by
      have := (implies_approximation K a.F z 0 (fun β => ω (G.partition_block.fst_2 β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have weighted_monomial_function := (prop_a_implies_approximation K hK a.F a.F a.canonical_lift_to_function 1 a.indexed_family_indep (fun α => (a.size α).2)
      (filtration_from_base K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have lam_ge_hundred := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at lam_ge_hundred
      omega
    have hd := prop_i_approx_dist K hK a.F _ _ _ _ _ _ 99 100 1 1 weighted_monomial_function h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_pos_zero_two := (V.shift_join 0 (fun β => ω (G.partition_block.fst_2 β)) γ).2
  have h_eval_inf : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.partition_block.fst_2 β)).step ((V.tag_of 0 (fun β => ω (G.partition_block.fst_2 β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.partition_block.fst_2 β), γ⟩ =
        (V.x 0 fun β => ω (G.partition_block.fst_2 β)).step ((V.tag_of 0 (fun β => ω (G.partition_block.fst_2 β)) γ : ℤ) : ℝ) := by
      simp only [main_data_bundle.auxiliary_structure_auxiliary_submodule_constructions.val, a.action_fixes_zero]
      exact A.act.one Unit _
    rw [← e]
    exact h_k_g_snd
  have hIB := two_t_t2_pow_t d K.J ((V.tag_of 0 (fun β => ω (G.partition_block.fst_2 β)) γ : ℤ) : ℝ) (K.scaled_lambda 3 * K.J)
    (K.scaled_lambda 10 * K.J) (K.scaled_lambda 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.partition_block.fst_2 β)) y'
    (x.eval V.val) (x'.eval V.val) h_tau_3 zero_locus_subset h_prime_4 j_squared_eq_neg_one h_eval_inf (hsub _ h_eq_identity) heU h_cast_ne_zero h_surjective_family
  obtain ⟨hr0, hr1⟩ := relation_bounded A a.q (x.eval V.val) (x'.eval V.val)
  have has_fderiv_at : a.evaluated_function 0 (x'.eval V.val) = local_height d a.q a.Λ (x'.eval V.val) := by
    simp [main_data_bundle.evaluated_function, a.action_fixes_zero]
  have relation_val_eq : a.evaluated_function z (x.eval V.val) = local_height d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.tag_of 0 (fun β => ω (G.partition_block.fst_2 β)) γ : ℤ) : ℝ) * valued_lattice.rel (x.eval V.val) (x'.eval V.val) ≤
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

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
