module

public import Proofs.convex_midpoint_identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem exists_good_approximant {a c : (product_finite_type → Γ) → W.M.F} (ha : eqv_and_measurable_structure a) (hc : eqv_and_measurable_structure c) (flat : Le c c)
    (compl : ∀ E, uniform_random_variable E → a E ⊞₂ c E = kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, stabilizer_of_fixed_point E v → normed_smul_metric_space.sieve_parameter_conditions (a E') a' v) ∧
      (∀ x, stabilizer_of_fixed_point E' x → is_nonpositive_on_special_set x → inner_product_form x (kernel_quotient_path_construction W E') ≤ inner_product_form x (a E') + inner_product_form x (c E') → normed_smul_metric_space.sieve_parameter_conditions (a E') a' x) ∧
      ∀ b, stabilizer_of_fixed_point (fun ω => E ω + E' ω) b → is_nonpositive_on_special_set b →
        inner_product_form b (kernel_quotient_path_construction W fun ω => E ω + E' ω) ≤ inner_product_form b (c fun ω => E ω + E' ω) → normed_smul_metric_space.sieve_parameter_conditions (a E') a' b := by
  obtain ⟨Z, -, morphism_evaluation_at_points⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block morphism_evaluation_at_points.symm
  have u₁ := indep_of_pair_fst hE
  have sum_problem_instance_parameters := indep_of_pair_snd hE
  have ind := pair_indep_of_joint_measurable hE
  have h_pair_independent := pair_indep_of_joint_measurable (pointwise_sum_is_sum_free hE)
  have ind₂ := pair_indep_of_joint_measurable (measurable_add_snd_of_pair hE)
  have u₃ := indep_of_pair_snd (pointwise_sum_is_sum_free hE)
  have order_bound : ∀ v : W.M.F, stabilizer_of_fixed_point E v → B.is_pull_family v := fun v boolean_component_weight =>
    (boolean_component_weight.mono (Z' := computable_pair_computable_function_closure_5_2 E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have h_support_bound : ∀ v : W.M.F, stabilizer_of_fixed_point E' v → B.is_pull_family v := fun v boolean_component_weight =>
    (boolean_component_weight.mono (Z' := computable_pair_computable_function_closure_5_2 E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have stabilizer_implies_pull : ∀ v : W.M.F, stabilizer_of_fixed_point (fun ω => E ω + E' ω) v → B.is_pull_family v := fun v boolean_component_weight =>
    (boolean_component_weight.mono (Z' := computable_pair_computable_function_closure_5_2 E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := satisfies_probabilistic_independence_bounds_2 (W := W) u₁.1
  have F₂ := satisfies_probabilistic_independence_bounds_2 (W := W) sum_problem_instance_parameters.1
  have top : B.top W = kernel_quotient_path_construction W E ⊞₂ kernel_quotient_path_construction W E' := hB.top.trans (independent_gaussian_additivity ind).1
  have sum : a E' ⊞₂ (kernel_quotient_path_construction W E ⊞₂ c E') = B.top W := by
    rw [add2_comm (a E'), ← (isometry_and_assoc_independent ind (loc_implies_of_map u₁.1) F₁ (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) (ha.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)).2,
      add2_comm (c E'), compl E' sum_problem_instance_parameters, top]
  obtain ⟨H_dominates_image, -, -, step_bound_transfer⟩ := swap_sum_components ⟨ha.phi_satisfies_property _ sum_problem_instance_parameters, h_support_bound _ (ha.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)⟩
    ⟨(norm_and_null_independent_shift ind (loc_implies_of_map u₁.1) F₁ (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)).2 (hc.phi_satisfies_property _ sum_problem_instance_parameters),
      (ball_nonempty_closed B).1.box _ (order_bound _ F₁) _ (h_support_bound _ (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters))⟩ sum
  have par : ∀ u, B.is_pull_family u → inner_product_form u (kernel_quotient_path_construction W E ⊞₂ kernel_quotient_path_construction W E') ≤ inner_product_form u (a E') + inner_product_form u (kernel_quotient_path_construction W E ⊞₂ c E') →
      normed_smul_metric_space.sieve_parameter_conditions (a E') ((kernel_quotient_path_construction W E ⊞₂ c E') ⊞₂ B.int_neg_primrec W) u := fun u hu h =>
    (H_dominates_image.step_decomposition_iff u).1 ((step_bound_transfer u hu).2 (top ▸ h))
  refine ⟨_, H_dominates_image, fun v boolean_component_weight => par v (order_bound v boolean_component_weight) ?_, fun x hx hN h => par x (h_support_bound x hx) ?_,
    fun b hb hN h => par b (stabilizer_implies_pull b hb) ?_⟩
  · rw [add2_comm (kernel_quotient_path_construction W E), add2_comm (kernel_quotient_path_construction W E), dist_symm_normed_cone_structure v, dist_symm_normed_cone_structure v, dist_symm_normed_cone_structure v,
      indep_meet_join_right_absorb ind.symm (loc_implies_of_map sum_problem_instance_parameters.1) F₂ F₁ boolean_component_weight, indep_meet_join_right_absorb ind.symm (hc.phi_satisfies_property _ sum_problem_instance_parameters) (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) F₁ boolean_component_weight,
      inner_prod_independent_families ind.symm (ha.phi_satisfies_property _ sum_problem_instance_parameters) (ha.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) boolean_component_weight, zero_add]
  · rwa [dist_symm_normed_cone_structure x (_ ⊞₂ _), dist_symm_normed_cone_structure x (_ ⊞₂ _), indep_meet_join_right_absorb ind (loc_implies_of_map u₁.1) F₁ F₂ hx,
      indep_meet_join_right_absorb ind (loc_implies_of_map u₁.1) F₁ (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) hx, dist_symm_normed_cone_structure _ x, dist_symm_normed_cone_structure _ x]
  · have sum_type_reassoc : kernel_quotient_path_construction W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, add2_comm (a E), add2_comm _ (c E'), add2_comm _ (c E'),
        (isometry_and_assoc_independent ind.symm (hc.phi_satisfies_property _ sum_problem_instance_parameters) (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) (hc.eqv.holds_operator_norm_indicator_properties u₁) (ha.eqv.holds_operator_norm_indicator_properties u₁)).2]
    have h₁ := inner_add_le_right b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := inner_add_le_right b (c fun ω => E ω + E' ω) (c E')
    rw [inner_prod_independent_families h_pair_independent.symm hN hb (ha.eqv.holds_operator_norm_indicator_properties u₁)] at h₁
    rw [inner_prod_independent_families ind₂.symm hN hb (hc.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)] at h₂
    rw [← le_const_map E E' hE, add2_comm, dist_symm_normed_cone_structure, indep_meet_join_right_absorb ind₂ (loc_implies_of_map sum_problem_instance_parameters.1) F₂ (satisfies_probabilistic_independence_bounds_2 u₃.1) hb, dist_symm_normed_cone_structure, sum_type_reassoc,
      inner_prod_independent_families ind₂.symm hN hb (ha.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)]
    linarith

theorem bilinear_identity {a c x b : (product_finite_type → Γ) → W.M.F} (ha : eqv_and_measurable_structure a) (hc : eqv_and_measurable_structure c) (hx : eqv_and_measurable_structure x) (hb : eqv_and_measurable_structure b)
    (hxb : eqv_and_measurable_structure fun E => x E ⊞₂ b E) (flat : Le c c) (h_le_refl_2 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, uniform_random_variable E → x (fun ω => -E ω) = x E) (compl : ∀ E, uniform_random_variable E → a E ⊞₂ c E = kernel_quotient_path_construction W E)
    (add : ∀ E, uniform_random_variable E → inner_product_form (x E) (kernel_quotient_path_construction W E) ≤ inner_product_form (x E) (a E) + inner_product_form (x E) (c E))
    (disjoint_spans_preserved : ∀ E, uniform_random_variable E → inner_product_form (b E) (kernel_quotient_path_construction W E) ≤ inner_product_form (b E) (c E)) (ϱ : ℝ≥0) {E E' : product_finite_type → Γ} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    proj_onto_config_range E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', H_dominates_image, h_approx_bound_12, h_approx_bound_4, good_approx⟩ := exists_good_approximant ha hc flat compl hE
  have u₁ := indep_of_pair_fst hE
  have sum_problem_instance_parameters := indep_of_pair_snd hE
  have h_pair_independent := pair_indep_of_joint_measurable (pointwise_sum_is_sum_free hE)
  have ind₂ := pair_indep_of_joint_measurable (measurable_add_snd_of_pair hE)
  have u₃ := indep_of_pair_snd (pointwise_sum_is_sum_free hE)
  set S : product_finite_type → Γ := fun ω => E ω + E' ω with hS
  have algebraic_fixed_by_valuation := (config_range_nonempty_closed (X := W.M.F) E').1.smul ϱ _ (ha.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [add2_comm, (isometry_and_assoc_independent ind₂.symm (hxb.phi_satisfies_property _ u₃) (hxb.eqv.holds_operator_norm_indicator_properties u₃) (hx.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) algebraic_fixed_by_valuation).2, add2_comm _ (x E')]
  have eval_with_bound : normed_smul_metric_space.sieve_parameter_conditions (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(isometry_and_assoc_independent ind₂ (hx.phi_satisfies_property _ sum_problem_instance_parameters) (hx.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) (hx.eqv.holds_operator_norm_indicator_properties u₃) (hb.eqv.holds_operator_norm_indicator_properties u₃)).2, add2_comm (x E'),
      h_le_refl_2 E E' hE]
    exact normed_smul_metric_space.sieve_parameter_conditions.box H_dominates_image
      (normed_smul_metric_space.sieve_parameter_conditions.box H_dominates_image (h_approx_bound_12 _ (hx.eqv.holds_operator_norm_indicator_properties u₁)) (h_approx_bound_4 _ (hx.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) (hx.phi_satisfies_property _ sum_problem_instance_parameters) (add _ sum_problem_instance_parameters)))
      (good_approx _ (hb.eqv.holds_operator_norm_indicator_properties u₃) (hb.phi_satisfies_property _ u₃) (disjoint_spans_preserved _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (measurable_comp_equiv (pointwise_sum_is_sum_free hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := config_range_nonempty_closed (X := W.M.F) E
  rw [proj_onto_config_range, projection_unique_by_inner_product cone.1 cone.2 (z' := x E) fun v boolean_component_weight => ?_]
  · exact proj_of_mem_eq_self (cone.1.cone_is_star_convex cone.2) (hx.eqv.holds_operator_norm_indicator_properties u₁)
  · rw [split, dist_symm_normed_cone_structure, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul H_dominates_image ϱ) (eval_with_bound.subrelation_scalar_mult ϱ) ((h_approx_bound_12 v boolean_component_weight).subrelation_scalar_mult ϱ), shift,
      dist_symm_normed_cone_structure v, dist_symm_normed_cone_structure v, inner_prod_independent_families (pair_indep_of_joint_measurable hE).symm ((ha.phi_satisfies_property _ sum_problem_instance_parameters).smul ϱ) algebraic_fixed_by_valuation boolean_component_weight, add_zero, add2_comm,
      indep_meet_join_right_absorb h_pair_independent.symm (hxb.phi_satisfies_property _ u₃) (hxb.eqv.holds_operator_norm_indicator_properties u₃) (hx.eqv.holds_operator_norm_indicator_properties u₁) boolean_component_weight]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
