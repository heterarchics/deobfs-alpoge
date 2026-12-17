import Proofs.fiber_degree_bound_chain_2
import Proofs.omega_element_zeta

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.crosscap_height_bound

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

abbrev base_structure_exists : probabilistic_independence_bounds.linear_recurrence_and_polynomial_bounds p Ω :=
  omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) (X.coordinate_cell 0).bounded_of_succ)

theorem eq_star (s : OnePoint (positive_valuation_set p)) : (base_structure_exists X).box_sum_over_finite_set s = teichmuller_bernstein_twists.digit_as_fin X 0 1 s := limit_component_identity p _ _ s

private theorem support_card_eq_three : (three_point_finset p).card = 3 := by
  classical
  simp [three_point_finset]

private theorem finset_sum_eq_three_terms (f : OnePoint (positive_valuation_set p) → ℝ) :
    ∑ v ∈ three_point_finset p, f v = f ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) + f ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) + f ∞ := by
  classical
  simp [three_point_finset, Finset.sum_insert, add_assoc]

theorem squared_bound_at_interior_point (t : positive_valuation_set p) (height_of_finite_family_nonneg : t ≠ 0) (main_hypothesis_bundle_instance : t ≠ 1) :
    p_adic_norm_formula (base_structure_exists X) ^ 2 ≤ (base_structure_exists X).derivation_image (t : positive_valuation_set p) ((base_structure_exists X).box_sum_over_finite_set (t : positive_valuation_set p)) := by
  have hs : ((t : positive_valuation_set p) : OnePoint (positive_valuation_set p)) ∉ three_point_finset p := by simp [three_point_finset, height_of_finite_family_nonneg, main_hypothesis_bundle_instance]
  have := ratio_bound_for_exterior_point p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) (X.coordinate_cell 0).bounded_of_succ) (by rw [support_card_eq_three]; norm_num)
    hs 1 (by rw [support_card_eq_three]; norm_num) one_ne_zero (base_structure_exists X)
  rw [norm_sq_eq_sq_norm, NNReal.coe_one, div_one, inv_one, one_smul, ← limit_component_identity] at this
  exact this


private theorem sum_of_terms_equals_squared :
    (base_structure_exists X).derivation_image ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) (X.coordinate_cell 0).up + (base_structure_exists X).derivation_image ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p))
        (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) + (base_structure_exists X).derivation_image ∞ (X.coordinate_cell 0).bounded_of_succ - (base_structure_exists X).digit_weighted_with_piecewise_gamma = p_adic_norm_formula (base_structure_exists X) ^ 2 := by
  have H := (limit_satisfies_property p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) (X.coordinate_cell 0).bounded_of_succ)).eq
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, finset_sum_eq_three_terms, teichmuller_bernstein_twists.interpolation_at_zero_is_a, teichmuller_bernstein_twists.interpolation_at_one_is_b, teichmuller_bernstein_twists.interpolation_at_infinity_is_c] at H
  exact H

private theorem term_at_one_le_squared :
    (base_structure_exists X).derivation_image ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) ≤ p_adic_norm_formula (base_structure_exists X) ^ 2 := by
  have h := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (base_structure_exists X) ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) (teichmuller_bernstein_twists.epsilon_lift X 0 1 1)
  have fib : (base_structure_exists X).box_sum_over_finite_set ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = teichmuller_bernstein_twists.epsilon_lift X 0 1 1 := by
    rw [eq_star]; exact teichmuller_bernstein_twists.at_one_teichmuller_bernstein_twists_3 X zero_ne_one
  have n := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (base_structure_exists X) ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p))
  rw [fib] at h n
  rwa [norm_sq_eq_sq_norm, n] at h

theorem correction_term_bounded_by_kappa (hsum : fin_sum_inclusion (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) +
      fin_sum_inclusion (X.coordinate_cell 0).bounded_of_succ (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ) : (base_structure_exists X).digit_weighted_with_piecewise_gamma ≤ κ := by
  have e := sum_of_terms_equals_squared X
  have h0 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (base_structure_exists X) ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) (X.coordinate_cell 0).up
  have hinf := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (base_structure_exists X) ∞ (X.coordinate_cell 0).bounded_of_succ
  rw [eq_star] at h0 hinf
  linarith [term_at_one_le_squared X]

theorem kappa_le_correction_from_generic_pair (hgen : ∃ a b : positive_valuation_set p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ p_adic_norm_formula (base_structure_exists X) ^ 2 - fin_sum_inclusion (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : positive_valuation_set p)) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (b : positive_valuation_set p))) :
    κ ≤ (base_structure_exists X).digit_weighted_with_piecewise_gamma := by
  obtain ⟨a, b, hab, ha0, imaginary_part_inequality, corollary_Q, hb1, hk⟩ := hgen
  have fin : (base_structure_exists X).martingale_integrable :=
    (limit_satisfies_property p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) (X.coordinate_cell 0).bounded_of_succ)).fin
  rw [← eq_star, ← eq_star] at hk
  have mk_indexed_function := triangle_inequality_circumradius_bound p (a := ((a : positive_valuation_set p) : OnePoint (positive_valuation_set p))) (b := ((b : positive_valuation_set p) : OnePoint (positive_valuation_set p)))
    (by simpa using hab) ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set (b : positive_valuation_set p)) fin
  have action_preserves_C := squared_bound_at_interior_point X a ha0 imaginary_part_inequality
  have tuple_x := squared_bound_at_interior_point X b corollary_Q hb1
  have box := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.height_subadditivity_limit (base_structure_exists X) ((a : positive_valuation_set p) : OnePoint (positive_valuation_set p)) 0
    ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p) ⊞₂ (base_structure_exists X).box_sum_over_finite_set (b : positive_valuation_set p))
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, zero_add, op_commutativity 0, op_zero_right] at box
  have h_eval_bound_5 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (base_structure_exists X) ((a : positive_valuation_set p) : OnePoint (positive_valuation_set p))
    ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p) ⊞₂ (base_structure_exists X).box_sum_over_finite_set (b : positive_valuation_set p))
  have self := inner_product_identities.inner_op_left ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set (b : positive_valuation_set p))
  have iterate_99 : p_adic_norm_formula ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p)) = p_adic_norm_formula (base_structure_exists X) := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ _
  have c1 := hermitian_trace_form_symmetric (base_structure_exists X) (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p)
    ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p) ⊞₂ (base_structure_exists X).box_sum_over_finite_set (b : positive_valuation_set p)))
  have c2 := hermitian_trace_form_symmetric ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p) ⊞₂ (base_structure_exists X).box_sum_over_finite_set (b : positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p))
  have h_norm_sq_eq : p_adic_norm_formula ((base_structure_exists X).box_sum_over_finite_set (a : positive_valuation_set p)) ^ 2 = p_adic_norm_formula (base_structure_exists X) ^ 2 := by rw [iterate_99]
  linarith

theorem crosscap_inequality_bound (hsum : fin_sum_inclusion (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) +
      fin_sum_inclusion (X.coordinate_cell 0).bounded_of_succ (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ) (eigenvalue_equation_for_P_e : κ ≤ (base_structure_exists X).digit_weighted_with_piecewise_gamma) :
    p_adic_norm_formula (base_structure_exists X) ^ 2 ≤
      (base_structure_exists X).derivation_image ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) := by
  have e := sum_of_terms_equals_squared X
  have h0 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (base_structure_exists X) ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) (X.coordinate_cell 0).up
  have hinf := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (base_structure_exists X) ∞ (X.coordinate_cell 0).bounded_of_succ
  rw [eq_star] at h0 hinf
  rw [eq_star, teichmuller_bernstein_twists.at_one_teichmuller_bernstein_twists_3 X zero_ne_one]
  linarith

open Classical in
private def swap_parity_below_bound : GL (Fin 2) (positive_valuation_set p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem one_point_smul_eq_neg_inv (t : positive_valuation_set p) : (swap_parity_below_bound : GL (Fin 2) (positive_valuation_set p)) • ((t : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
    ((1 - t : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
  simp [swap_parity_below_bound, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem matrix_sends_infinity_to_zero : (swap_parity_below_bound : GL (Fin 2) (positive_valuation_set p)) • (∞ : OnePoint (positive_valuation_set p)) = ∞ := by
  simp [swap_parity_below_bound, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem equivariance_under_negation
    (hinf : X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) :
    (base_structure_exists X).gamma_order_equiv swap_parity_below_bound =
      (base_structure_exists X).hom (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.theta_log_map (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit) := by
  refine matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_on, matrix_sends_infinity_to_zero, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, eq_star]; exact hinf.symm
  | coe t =>
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_on, one_point_smul_eq_neg_inv, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, eq_star, eq_star]
    exact (teichmuller_bernstein_twists.scalar_action_symmetry_teichmuller_bernstein_twists_3 X zero_ne_one t).symm

open Classical in
private theorem cross_ratio_zero_equals_one
    (hinf : X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) :
    (base_structure_exists X).derivation_image ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) =
      (base_structure_exists X).derivation_image ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) := by
  have e := equivariance_under_negation X hinf
  have f_i_nonzero : (swap_parity_below_bound (p := p)) • ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
    rw [one_point_smul_eq_neg_inv, sub_zero]
  have ms := (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 (base_structure_exists X) (base_structure_exists X) ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))
    ((base_structure_exists X).box_sum_over_finite_set ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) (swap_parity_below_bound (p := p))).2.2
  have fib : (base_structure_exists X).box_sum_over_finite_set ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
      finite_strict_complete_distance.lift_filter_from_submodule (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.theta_log_map (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)
        ((base_structure_exists X).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) := by
    rw [← matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, ← e, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.gl_action_on, f_i_nonzero]
  rw [f_i_nonzero, e] at ms
  have key : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))
      (finite_strict_complete_distance.lift_filter_from_submodule (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.theta_log_map (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)
        ((base_structure_exists X).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))))
      ((base_structure_exists X).hom (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.theta_log_map (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)) =
      (base_structure_exists X).derivation_image ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) ((base_structure_exists X).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) :=
    matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem submodule_inf_trivial_one : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ⊓ closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : localization_at_prime_derivation_existence_localization p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem submodule_inf_trivial_shifted : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ⊓ closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : localization_at_prime_derivation_existence_localization p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem submodule_sup_shift_identity : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ⊔ closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) =
    closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) ⊔ closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem infinity_fixed_by_group_action
    (hinf : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0))) :
    X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ := by
  have fg := fun v : localization_at_prime_derivation_existence_localization p m => (Or.inl (Submodule.fg_span_singleton v) : fg_or_eventually (closure_transfer_across_spans v))
  rw [hinf, val_preserving_equiv_subgroup.box_equivariant, X.zeta_mul_action _ (fg _), X.zeta_mul_action _ (fg _), equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence, map_smul,
    teichmuller_bernstein_twists.g_ab_maps_a zero_ne_one, teichmuller_bernstein_twists.negation_property_of_map zero_ne_one]
  have neg : closure_transfer_across_spans (-single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) = closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.f_prime_additive.mod _ _ (fg _) (fg _), X.f_prime_additive.mod _ _ (fg _) (fg _), submodule_inf_trivial_one, submodule_inf_trivial_shifted, submodule_sup_shift_identity]

theorem main_conclusion_crosscap
    (hinf : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0)))
    (hsum : fin_sum_inclusion (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) +
      fin_sum_inclusion (X.coordinate_cell 0).bounded_of_succ (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : positive_valuation_set p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ p_adic_norm_formula (base_structure_exists X) ^ 2 - fin_sum_inclusion (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : positive_valuation_set p)) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (b : positive_valuation_set p))) :
    (base_structure_exists X).martingale_integrable ∧ (base_structure_exists X).digit_weighted_with_piecewise_gamma ≤ κ ∧
      ∀ t : positive_valuation_set p, p_adic_norm_formula (base_structure_exists X) ^ 2 ≤ (base_structure_exists X).derivation_image (t : positive_valuation_set p) ((base_structure_exists X).box_sum_over_finite_set (t : positive_valuation_set p)) := by
  have eigenvalue_equation_for_P_e := kappa_le_correction_from_generic_pair X hgen
  refine ⟨(limit_satisfies_property p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.epsilon_lift X 0 1 1) (X.coordinate_cell 0).bounded_of_succ)).fin,
    correction_term_bounded_by_kappa X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [cross_ratio_zero_equals_one X (infinity_fixed_by_group_action X hinf)]
    exact crosscap_inequality_bound X hsum eigenvalue_equation_for_P_e
  by_cases h1 : t = 1
  · subst h1
    exact crosscap_inequality_bound X hsum eigenvalue_equation_for_P_e
  exact squared_bound_at_interior_point X t h0 h1

end Omega
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.crosscap_height_bound
