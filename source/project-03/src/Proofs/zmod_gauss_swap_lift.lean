module

public import Proofs.polynomial_eval_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

private theorem dist_sq_expansion_probabilistic_independence_bounds {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : normed_smul_metric_space.sieve_parameter_conditions n n' a) (hb : normed_smul_metric_space.sieve_parameter_conditions n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm_from_origin n ^ 2 + 2 * (inner_product_form n a - inner_product_form n b) := by
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, norm_add_sq_x, dist_symm_normed_cone_structure _ b, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right h ha hb, dist_symm_normed_cone_structure b a, dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η l : ℝ}

private theorem interval_indicator_measurable_bounded (η l : ℝ) (_ : ℕ) : measurable_bdd_above_condition p (interval_indicator_probabilistic_independence_bounds_2 η l) := satisfies_probabilistic_independence_bounds_3 η l
private theorem complement_interval_indicator_measurable_bounded (η l : ℝ) (_ : ℕ) : measurable_bdd_above_condition p (1 - interval_indicator_probabilistic_independence_bounds_2 η l) := (measurable_bdd_above_condition.const 1).sub_2 (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1

private theorem decomposition_orthogonality {j : ℕ} {L : product_finite_type → ZMod (p ^ j)} (hL : uniform_random_variable L) :
    evaluation_construction_data D η l j L ⊞₂ constant_gamma_eta D η l j L = kernel_quotient_path_construction W L ∧ inner_product_form (evaluation_construction_data D η l j L) (constant_gamma_eta D η l j L) = 0 := by
  have cases : ∀ μ, interval_indicator_probabilistic_independence_bounds_2 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_2 η l μ = 1 := fun μ => by by_cases h : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, h]
  obtain ⟨add, -, prod⟩ := weighted_measure_linearity (D := D) (complement_interval_indicator_measurable_bounded η l) (interval_indicator_measurable_bounded η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← weighted_measure_ones_equals_plain (D := D) hL]
    refine congrArg (digit_weighted_sum D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : product_finite_type → ZMod (p ^ (n + 1))} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E'))
private def swap_lift (E E' : product_finite_type → ZMod (p ^ (n + 1))) : product_finite_type → ZMod (p ^ (n + 1)) := matrix_weighted_pair_combination E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem swap_lift_symmetric (E E' : product_finite_type → ZMod (p ^ (n + 1))) : swap_lift E E' = swap_lift E' E := by
  refine funext fun ω => (digit_decomposition_bijective _).1 (funext fun i => ?_)
  refine (congrFun (commutes_with_derivative_probabilistic_independence_bounds_2 E E' _ i.2) ω).trans (.trans ?_ (congrFun (commutes_with_derivative_probabilistic_independence_bounds_2 E' E _ i.2) ω).symm)
  simp [one_point_linear_combination, add_comm]

include hE
omit [W.IsDense] in
private theorem swap_lift_validity : uniform_random_variable (computable_pair_computable_function_closure_5_2 (swap_lift E E') E') ∧ uniform_random_variable (computable_pair_computable_function_closure_5_2 (swap_lift E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  exact ⟨of_decomposed_pair _ hE, swap_lift_symmetric E E' ▸ of_decomposed_pair _ (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem weight_swap_identity : m_f_from_family W _ ![E, E'] = m_f_from_family W _ ![swap_lift E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  rw [swap_lift_symmetric]
  refine .trans ?_ ((holds_for_pair_probabilistic_independence_bounds E' E (1 : ZMod p)).eval_generator (pair_independent.2 (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [m_f_from_family, m_f_from_family, sum_fin_two, sum_fin_two, add2_comm]
  rfl

private theorem existence_of_complement_probabilistic_independence_bounds {𝒦 : Set W.M.F} (cone_indep_bounds : filtration_structure_probabilistic_independence_bounds D ![E, E'] 𝒦) : ∃ Y', constant_gamma_eta D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, stabilizer_of_fixed_point E x → normed_smul_metric_space.sieve_parameter_conditions (constant_gamma_eta D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, normed_smul_metric_space.sieve_parameter_conditions (constant_gamma_eta D η l _ E') Y' x) ∧
    normed_smul_metric_space.sieve_parameter_conditions (constant_gamma_eta D η l _ E') Y' (evaluation_construction_data D η l _ (swap_lift E E')) := by
  obtain ⟨T, -, ind⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (swap_lift_validity hE).1
  have h₃₁ := (indep_pair_iff_probabilistic_independence_bounds_2.1 (swap_lift_validity hE).2).2.2
  have param_b_n_k_product : eqv_and_measurable_structure (constant_gamma_eta D η l (n + 1)) := weighted_measure_well_defined (interval_indicator_measurable_bounded η l)
  have indexed_case : eqv_and_measurable_structure (evaluation_construction_data D η l (n + 1)) := weighted_measure_well_defined (complement_interval_indicator_measurable_bounded η l)
  have ker : ∀ ω ω', computable_pair_computable_function_closure_5_2 E E' ω = computable_pair_computable_function_closure_5_2 E E' ω' ↔ computable_pair_computable_function_closure_5_2 (swap_lift E E') E' ω = computable_pair_computable_function_closure_5_2 (swap_lift E E') E' ω' := fun ω ω' => by
    have := (holds_for_pair_probabilistic_independence_bounds E E' (1 : ZMod p)).psi_bot_comap ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, is_nonpositive_on_special_set z ∧ B.is_pull_family z := fun z hz => ⟨cone_indep_bounds.phi_satisfies_property z hz, ((cone_indep_bounds.fix z hz).mono (Z' := computable_pair_computable_function_closure_5_2 E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have def_height_bounds_and_constructions_5 : constant_gamma_eta D η l _ E ∈ 𝒦 ∧ constant_gamma_eta D η l _ E' ∈ 𝒦 := ⟨cone_indep_bounds.digit_weighted_sum (interval_indicator_measurable_bounded η l) 0, cone_indep_bounds.digit_weighted_sum (interval_indicator_measurable_bounded η l) 1⟩
  have floor_scaled_decay : evaluation_construction_data D η l _ E ∈ 𝒦 ∧ evaluation_construction_data D η l _ E' ∈ 𝒦 := ⟨cone_indep_bounds.digit_weighted_sum (complement_interval_indicator_measurable_bounded η l) 0, cone_indep_bounds.digit_weighted_sum (complement_interval_indicator_measurable_bounded η l) 1⟩
  have mF : kernel_quotient_path_construction W E ∈ 𝒦 := (decomposition_orthogonality (D := D) (η := η) (l := l) h₁).1 ▸ cone_indep_bounds.flat.box _ floor_scaled_decay.1 _ def_height_bounds_and_constructions_5.1
  have int_matrix_to_complex_matrix := cone_indep_bounds.flat.box _ mF _ floor_scaled_decay.2
  have sum : constant_gamma_eta D η l _ E' ⊞₂ (kernel_quotient_path_construction W E ⊞₂ evaluation_construction_data D η l _ E') = B.top W := by
    rw [add2_comm, cone_indep_bounds.flat.shift_assoc mF floor_scaled_decay.2 def_height_bounds_and_constructions_5.2, (decomposition_orthogonality h₂).1, hB.top, (independent_gaussian_additivity h₁₂).1]
  obtain ⟨H_dominates_image, -, -, step_bound_transfer⟩ := swap_sum_components (on _ def_height_bounds_and_constructions_5.2) (on _ int_matrix_to_complex_matrix) sum
  simp only [H_dominates_image.step_decomposition_iff] at step_bound_transfer
  refine ⟨_, H_dominates_image, fun x hx => (step_bound_transfer x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (step_bound_transfer x (on x hx).2).2 ?_, (step_bound_transfer _ (((indexed_case.eqv.holds_operator_norm_indicator_properties h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := inner_add_le_right x (kernel_quotient_path_construction W E) (evaluation_construction_data D η l _ E')
    rw [dist_symm_normed_cone_structure x (evaluation_construction_data ..), inner_prod_independent_families h₁₂.symm (indexed_case.phi_satisfies_property _ h₂) (indexed_case.eqv.holds_operator_norm_indicator_properties h₂) hx] at this
    rw [hB.top, (independent_orthogonal_projection h₁₂ hx).1, dist_symm_normed_cone_structure x (constant_gamma_eta ..), inner_prod_independent_families h₁₂.symm (param_b_n_k_product.phi_satisfies_property _ h₂) (param_b_n_k_product.eqv.holds_operator_norm_indicator_properties h₂) hx]
    linarith
  · rw [← sum, cone_indep_bounds.flat.add _ def_height_bounds_and_constructions_5.2 _ int_matrix_to_complex_matrix _ hx]
  ·
    obtain ⟨h_filtration, h'⟩ := filtration_exists D (pair_independent.2 (swap_lift_validity hE).1)
    have greedy_orthogonal_outside : ∀ {Z : product_finite_type → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (swap_lift E E') Z → stabilizer_of_fixed_point Z y →
        inner_product_form (evaluation_construction_data D η l _ (swap_lift E E')) y = 0 := fun h => inner_prod_independent_families h (indexed_case.phi_satisfies_property _ h₃) (indexed_case.eqv.holds_operator_norm_indicator_properties h₃)
    have half_module : evaluation_construction_data D η l _ (swap_lift E E') ⊞₂ evaluation_construction_data D η l _ E' = evaluation_construction_data D η l _ E ⊞₂ evaluation_construction_data D η l _ E' := by
      rw [evaluation_construction_data, swap_lift]
      exact convolution_decomposition_identity_probabilistic_independence_bounds _ hE (complement_interval_indicator_measurable_bounded η l)
    have e₁ : inner_product_form (evaluation_construction_data D η l _ (swap_lift E E')) (B.top W) = norm_from_origin (evaluation_construction_data D η l _ (swap_lift E E')) ^ 2 := by
      have h_prob_independence : evaluation_construction_data D η l _ (swap_lift E E') ∈ h_filtration := h'.digit_weighted_sum (complement_interval_indicator_measurable_bounded η l) 0
      have mY' : constant_gamma_eta D η l _ (swap_lift E E') ∈ h_filtration := h'.digit_weighted_sum (interval_indicator_measurable_bounded η l) 0
      have top : B.top W = kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (swap_lift E E') E') :=
        hB.top.trans (invariant_under_mutual_refinement (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (independent_orthogonal_projection h₃₂ (indexed_case.eqv.holds_operator_norm_indicator_properties h₃)).1,
        ← (decomposition_orthogonality (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ h_prob_independence _ mY' _ h_prob_independence, dist_self_eq_norm_sq,
        (decomposition_orthogonality h₃).2, add_zero]
    have e₂ := inner_add_le_right (evaluation_construction_data D η l _ (swap_lift E E')) (constant_gamma_eta D η l _ E) (evaluation_construction_data D η l _ (swap_lift E E') ⊞₂ evaluation_construction_data D η l _ E')
    have e₃ := inner_add_le_right (evaluation_construction_data D η l _ (swap_lift E E')) (evaluation_construction_data D η l _ (swap_lift E E')) (evaluation_construction_data D η l _ E')
    rw [dist_self_eq_norm_sq, greedy_orthogonal_outside h₃₂ (indexed_case.eqv.holds_operator_norm_indicator_properties h₂)] at e₃
    rw [greedy_orthogonal_outside h₃₁ (param_b_n_k_product.eqv.holds_operator_norm_indicator_properties h₁)] at e₂
    rw [e₁, greedy_orthogonal_outside h₃₂ (param_b_n_k_product.eqv.holds_operator_norm_indicator_properties h₂), ← (decomposition_orthogonality (D := D) (η := η) (l := l) h₁).1, add2_comm (evaluation_construction_data D η l _ E),
      cone_indep_bounds.flat.shift_assoc def_height_bounds_and_constructions_5.1 floor_scaled_decay.1 floor_scaled_decay.2, ← half_module]
    linarith

private theorem norm_inequality_probabilistic_independence_bounds_3 (c ϱ t : ℝ≥0) {x : W.M.F} (hx : stabilizer_of_fixed_point E x) :
    (norm_from_origin (c • constant_gamma_eta D η l _ E) - norm_from_origin x) ^ 2 + norm_from_origin (c • evaluation_construction_data D η l _ (swap_lift E E')) ^ 2 + norm_from_origin (ϱ • constant_gamma_eta D η l _ E') ^ 2 ≤
      dist ((c • evaluation_construction_data D η l _ (swap_lift E E') ⊞₂ (c • constant_gamma_eta D η l _ E ⊞₂ ϱ • constant_gamma_eta D η l _ E')) ⊞₂ t • m_f_from_family W _ ![E, E'])
        (x ⊞₂ t • m_f_from_family W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (swap_lift_validity hE).1
  have h₃₁ := (indep_pair_iff_probabilistic_independence_bounds_2.1 (swap_lift_validity hE).2).2.2
  have param_b_n_k_product : eqv_and_measurable_structure (constant_gamma_eta D η l (n + 1)) := weighted_measure_well_defined (interval_indicator_measurable_bounded η l)
  have indexed_case : eqv_and_measurable_structure (evaluation_construction_data D η l (n + 1)) := weighted_measure_well_defined (complement_interval_indicator_measurable_bounded η l)
  obtain ⟨𝒦, cone_indep_bounds⟩ := filtration_exists D (pair_independent.2 hE)
  obtain ⟨Y', H_dominates_image, trivial_parameter_existence_with_volume, h_complement_3, complement_prob_indep_bound⟩ := existence_of_complement_probabilistic_independence_bounds (η := η) (l := l) hE cone_indep_bounds
  have H_dominates_image := dist_zero_scalar_mul H_dominates_image ϱ
  have weierstrass_rhs_toK := (complement_prob_indep_bound.smul c).subrelation_scalar_mult ϱ
  have indexed_family_pullback_along_sigma := ((trivial_parameter_existence_with_volume _ (param_b_n_k_product.eqv.holds_operator_norm_indicator_properties h₁)).smul c).subrelation_scalar_mult ϱ
  have h_subrel_scalar := ((h_complement_3 _ cone_indep_bounds.eval_generator).smul t).subrelation_scalar_mult ϱ
  have one_point_to_k := (trivial_parameter_existence_with_volume x hx).subrelation_scalar_mult ϱ
  have smul_zero_is_zero := weierstrass_rhs_toK.box H_dominates_image indexed_family_pullback_along_sigma
  have greedy_orthogonal_outside : ∀ {Z : product_finite_type → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → stabilizer_of_fixed_point Z y → inner_product_form (ϱ • constant_gamma_eta D η l _ E') y = 0 :=
    fun h hy => by rw [bregman_smul_left, inner_prod_independent_families h.symm (param_b_n_k_product.phi_satisfies_property _ h₂) (param_b_n_k_product.eqv.holds_operator_norm_indicator_properties h₂) hy, mul_zero]
  have const_in_poly_filtration := (config_range_nonempty_closed _).1.smul c _ (indexed_case.eqv.holds_operator_norm_indicator_properties h₃)
  have threshold_bound_height_bound_thue_siegel := (config_range_nonempty_closed _).1.smul c _ (param_b_n_k_product.eqv.holds_operator_norm_indicator_properties h₁)
  rw [← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image weierstrass_rhs_toK indexed_family_pullback_along_sigma, add2_comm _ (t • _), ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image h_subrel_scalar smul_zero_is_zero, add2_comm (t • _),
    dist_sq_expansion_probabilistic_independence_bounds H_dominates_image (smul_zero_is_zero.box H_dominates_image h_subrel_scalar) (one_point_to_k.box H_dominates_image h_subrel_scalar), smul_zero_is_zero.norm_add_distrib H_dominates_image h_subrel_scalar, one_point_to_k.norm_add_distrib H_dominates_image h_subrel_scalar,
    weierstrass_rhs_toK.norm_add_distrib H_dominates_image indexed_family_pullback_along_sigma, greedy_orthogonal_outside h₃₂ const_in_poly_filtration, greedy_orthogonal_outside h₁₂ threshold_bound_height_bound_thue_siegel, greedy_orthogonal_outside h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨h_filtration, h'⟩ := filtration_exists D (pair_independent.2 (swap_lift_validity hE).2)
  have floor_scaled_decay : c • evaluation_construction_data D η l _ (swap_lift E E') ∈ h_filtration := h'.flat.smul c _ (h'.digit_weighted_sum (complement_interval_indicator_measurable_bounded η l) 0)
  have def_height_bounds_and_constructions_5 : c • constant_gamma_eta D η l _ E ∈ h_filtration := h'.flat.smul c _ (h'.digit_weighted_sum (interval_indicator_measurable_bounded η l) 1)
  have mQ : t • taylor_expand_map W _ (swap_lift E E') ∈ h_filtration := h'.flat.smul t _ (h'.frobenius_twist_def 0)
  have action_end : t • taylor_expand_map W _ E ∈ h_filtration := h'.flat.smul t _ (h'.frobenius_twist_def 1)
  have eval_mv_poly_times_discriminant_power := (config_range_nonempty_closed _).1.smul t _ (trunc_measurable_and_integrable (W := W) h₃).2
  have polynomial_expression_quadratic_form_packing_bounds := (config_range_nonempty_closed _).1.smul t _ (trunc_measurable_and_integrable (W := W) h₁).2
  have split : t • m_f_from_family W _ ![E, E'] = t • taylor_expand_map W _ (swap_lift E E') ⊞₂ t • taylor_expand_map W _ E := by
    rw [weight_swap_identity hE, m_f_from_family, sum_fin_two, smul_sup_x]
    rfl
  have h_box_decay := h'.flat.box _ floor_scaled_decay _ mQ
  rw [split, h'.flat.add_add_comm_cone floor_scaled_decay def_height_bounds_and_constructions_5 mQ action_end, add2_comm x, ← (isometry_and_assoc_independent h₃₁ (h'.phi_satisfies_property _ mQ) eval_mv_poly_times_discriminant_power polynomial_expression_quadratic_form_packing_bounds hx).2,
    (pythagorean_independent_families h₃₁ (h'.phi_satisfies_property _ h_box_decay) (h'.phi_satisfies_property _ mQ) (h'.phi_satisfies_property _ (h'.flat.box _ h_box_decay _ mQ)) ((config_range_nonempty_closed _).1.box _ const_in_poly_filtration _ eval_mv_poly_times_discriminant_power) eval_mv_poly_times_discriminant_power
      ((config_range_nonempty_closed _).1.box _ threshold_bound_height_bound_thue_siegel _ polynomial_expression_quadratic_form_packing_bounds) ((config_range_nonempty_closed _).1.box _ polynomial_expression_quadratic_form_packing_bounds _ hx)).1, add2_comm (c • evaluation_construction_data ..), dist_comm,
    dist_self_add_eq_norm, add_comm, add_le_add_iff_left, add2_comm, ← dist_self_add_eq_norm (t • taylor_expand_map W _ E) x,
    ← dist_self_add_eq_norm (t • taylor_expand_map W _ E) (c • constant_gamma_eta ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : sieve_parameter_conditions p η l) {G : modular_function_space W (n + 1)} (hG : good_function_structure_probabilistic_independence_bounds D η l (n + 1) G) {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ)
include h hG h_kernel_cond
private theorem approximate_low_rank_membership_via_weighted_pair : witt_congruence_pair (m_f_from_family W _ ![E, E']) (c • kernel_quotient_path_construction W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • evaluation_construction_data D η l _ (swap_lift E E') ⊞₂ (c • constant_gamma_eta D η l _ E ⊞₂ ϱ • constant_gamma_eta D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_2.1 (swap_lift_validity hE).1).1
  have line : one_point_linear_combination (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [one_point_linear_combination, ZMod.val_one]
  have hL : uniform_random_variable fun ω => E ω + E' ω := line ▸ (indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, measurable_bdd_above_condition p 1 := fun _ => measurable_bdd_above_condition.const 1
  have lift_upper_half_plane : ∀ L, uniform_random_variable L → digit_weighted_sum D (n + 1) (c • fun _ => 1) L = c • kernel_quotient_path_construction W L := fun L hL => by
    rw [(weighted_measure_linearity one one c hL).2.1, weighted_measure_ones_equals_plain hL]
  have mv_polynomial_split_var_equiv : digit_weighted_sum D (n + 1) (ϱ • fun _ => interval_indicator_probabilistic_independence_bounds_2 η l) E' = ϱ • constant_gamma_eta D η l _ E' :=
    (weighted_measure_linearity (interval_indicator_measurable_bounded η l) (interval_indicator_measurable_bounded η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, measurable_bdd_above_condition p γ → ∀ i, measurable_bdd_above_condition p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.prime_bound
  have adjoin_subalgebra := fun x y => convolution_bound_for_pair (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (interval_indicator_measurable_bounded η l 0))
    (x := x) (y := y)
  specialize adjoin_subalgebra (c • kernel_quotient_path_construction W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show one_point_swap_projection (p := p) E E' (1 : ZMod p) = E' from rfl, lift_upper_half_plane _ hL, mv_polynomial_split_var_equiv, ← swap_lift, lift_upper_half_plane _ h₃] at adjoin_subalgebra
  have of_target := adjoin_subalgebra ((config_range_nonempty_closed _).1.smul c _ (satisfies_probabilistic_independence_bounds_2 hL.1)) ((config_range_nonempty_closed _).1.smul ϱ _ (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties h₂))
    (witt_congruence_pair.Le_refl _ _) ((hG.of_target E' h₂).smul ϱ)
  obtain ⟨𝒦, cone_indep_bounds⟩ := filtration_exists D (pair_independent.2 (swap_lift_validity hE).1)
  have def_height_bounds_and_constructions_5 : constant_gamma_eta D η l _ (swap_lift E E') ∈ 𝒦 ∧ constant_gamma_eta D η l _ E' ∈ 𝒦 := cone_indep_bounds.pair_membership_in_k (interval_indicator_measurable_bounded η l)
  have floor_scaled_decay : evaluation_construction_data D η l _ (swap_lift E E') ∈ 𝒦 := (cone_indep_bounds.pair_membership_in_k (complement_interval_indicator_measurable_bounded η l)).1
  have half_module : constant_gamma_eta D η l _ (swap_lift E E') ⊞₂ constant_gamma_eta D η l _ E' = constant_gamma_eta D η l _ E ⊞₂ constant_gamma_eta D η l _ E' := by
    rw [constant_gamma_eta, swap_lift]
    exact convolution_decomposition_identity_probabilistic_independence_bounds _ hE (interval_indicator_measurable_bounded η l)
  have flat : c • constant_gamma_eta D η l _ E ⊞₂ ϱ • constant_gamma_eta D η l _ E' = c • constant_gamma_eta D η l _ (swap_lift E E') ⊞₂ ϱ • constant_gamma_eta D η l _ E' := by
    rw [← add_tsub_cancel_of_le h_kernel_cond, ← translation_additivity, ← translation_additivity, ← smul_sup_x, ← smul_sup_x, half_module]
  rw [flat, ← cone_indep_bounds.flat.shift_assoc (cone_indep_bounds.flat.smul c _ floor_scaled_decay) (cone_indep_bounds.flat.smul c _ def_height_bounds_and_constructions_5.1) (cone_indep_bounds.flat.smul ϱ _ def_height_bounds_and_constructions_5.2), ← smul_sup_x,
    (decomposition_orthogonality h₃).1]
  exact of_target

theorem good_function_structure_probabilistic_independence_bounds.inner_product_bound_probabilistic_independence_bounds {x : W.M.F} (hx : stabilizer_of_fixed_point E x) :
    inner_product_form (c • kernel_quotient_path_construction W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm_from_origin (c • G E) * norm_from_origin x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_2.1 (swap_lift_validity hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.eval_succ_poly h₁ fun a => Equiv.addRight a
  have tail_span := ge_of_tendsto' ((seminorm_as_limit_of_shifted_distances _ _ _).pow 2) fun t => norm_inequality_probabilistic_independence_bounds_3 (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (approximate_low_rank_membership_via_weighted_pair hE h hG h_kernel_cond).parallel_busemann_eq] at tail_span
  replace tail_span := tail_span.trans (pow_le_pow_left₀ (seminorm_nonneg_probabilistic_independence_bounds _ _ _) (seminorm_le_dist _ _ _) 2)
  have param_b_n_k_product : ∀ L, uniform_random_variable L → norm_from_origin (constant_gamma_eta D η l _ L) = norm_from_origin (G E) := fun L hL => by
    rw [← (hG.of_target L hL).C_measure_equals.2.1, ← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _), hG.rep_norm_squared h hL, hG.rep_norm_squared h h₁]
  have h_finite_place_log : norm_from_origin (kernel_quotient_path_construction W fun ω => E ω + E' ω) ^ 2 = norm_from_origin (evaluation_construction_data D η l _ (swap_lift E E')) ^ 2 + norm_from_origin (G E) ^ 2 := by
    have := norm_add_sq_x (evaluation_construction_data D η l _ (swap_lift E E')) (constant_gamma_eta D η l _ (swap_lift E E'))
    rw [(decomposition_orthogonality h₃).1, (decomposition_orthogonality h₃).2, param_b_n_k_product _ h₃, gaussian_variance_eq_entropy h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (gaussian_variance_eq_entropy hL.1).trans (hL.H.trans this)
  have greedy_orthogonal_outside : inner_product_form (kernel_quotient_path_construction W fun ω => E ω + E' ω) (G E') = 0 :=
    inner_prod_independent_families ind (loc_implies_of_map hL.1) (satisfies_probabilistic_independence_bounds_2 hL.1) (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties h₂)
  rw [dist_sq_formula_geodesic_square_embedding, norm_add_sq_x, smul_distance_invariant, greedy_orthogonal_outside] at tail_span
  simp only [norm_smul_normed_cone_structure, mul_pow, h_finite_place_log, param_b_n_k_product _ h₁, param_b_n_k_product _ h₂, (hG.of_target E' h₂).C_measure_equals.2.1] at tail_span ⊢
  nlinarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
