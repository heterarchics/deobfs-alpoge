module

public import Proofs.quadratic_form_evaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

private theorem dist_squared_translation_identity {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' a) (hb : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm_from_origin n ^ 2 + 2 * (inner_product_form n a - inner_product_form n b) := by
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, norm_sq_expansion, inner_symm_normed_cone_structure (a ⊞₂ n) b, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing h ha hb, inner_symm_normed_cone_structure b a,
    inner_symm_normed_cone_structure b n, inner_symm_normed_cone_structure a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η l : ℝ}

private theorem predicate_holds_for_transformed_value (η l : ℝ) (_ : ℕ) : measurable_bdd_above_on_Ico p (interval_indicator_probabilistic_independence_bounds_3 η l) := by
  exact indicator_measure_property η l
private theorem predicate_holds_for_complement (η l : ℝ) (_ : ℕ) : measurable_bdd_above_on_Ico p (1 - interval_indicator_probabilistic_independence_bounds_3 η l) := by
  exact (measurable_bdd_above_on_Ico.const (p := p) 1).comp_2 (indicator_measure_property (p := p) η l).1
private theorem orthogonality_of_constructed_elements {j : ℕ} {L : product_finite_type → ZMod (p ^ j)} (hL : uniform_random_variable L) :
    evaluation_construction_data D η l j L ⊞₂ constant_gamma_eta D η l j L = kernel_quotient_path_construction W L ∧ inner_product_form (evaluation_construction_data D η l j L) (constant_gamma_eta D η l j L) = 0 := by
  have height_zero_one_bound_2 : ∀ μ, interval_indicator_probabilistic_independence_bounds_3 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_3 η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  have hs := weight_family_linearity (D := D) (predicate_holds_for_complement η l) (predicate_holds_for_transformed_value η l) 1 hL
  rw [evaluation_construction_data, constant_gamma_eta, ← hs.1, hs.2.2, ← unit_weight_recovers_W hL]
  constructor
  · congr 1
    funext i μ
    rcases height_zero_one_bound_2 μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases height_zero_one_bound_2 μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : product_finite_type → ZMod (p ^ (n + 1))} (hE : uniform_random_variable (shifted_pair E E'))
private def def_symmetric_difference_op (E E' : product_finite_type → ZMod (p ^ (n + 1))) : product_finite_type → ZMod (p ^ (n + 1)) :=
  matrix_weighted_pair_combination E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem symmetric_difference_op_commutative (E E' : product_finite_type → ZMod (p ^ (n + 1))) : def_symmetric_difference_op E E' = def_symmetric_difference_op E' E := by
  funext ω
  simp [def_symmetric_difference_op, matrix_weighted_pair_combination, zmod_digitwise_reconstruction, mod_p_linear_combination, integral_step_def, one_point_to_matrix_probabilistic_independence_bounds_3, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem predicate_preserved_under_op : uniform_random_variable (shifted_pair (def_symmetric_difference_op E E') E') ∧ uniform_random_variable (shifted_pair (def_symmetric_difference_op E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  refine ⟨satisfies_property_probabilistic_independence_bounds ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [symmetric_difference_op_commutative]
  exact satisfies_property_probabilistic_independence_bounds ((1 : ZMod p) : OnePoint (ZMod p)) (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem weight_function_equality_probabilistic_independence_bounds : multilinear_form_from_evaluations W _ ![E, E'] = multilinear_form_from_evaluations W _ ![def_symmetric_difference_op E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  rw [symmetric_difference_op_commutative]
  refine Eq.trans ?_ (equivalence_of_kernels.full_family_in_kernel (W := W)
    (pair_satisfies_relation E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (equidistributed_pair_iff.2 (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold multilinear_form_from_evaluations
  rw [fin_two_sum_eq_pair_add, fin_two_sum_eq_pair_add]
  exact op_commutativity _ _
private theorem existence_of_orthogonal_complement_probabilistic_independence_bounds {𝒦 : Set W.M.F} (cone_indep_bounds : filtration_structure_probabilistic_independence_bounds D ![E, E'] 𝒦) :
    ∃ Y', constant_gamma_eta D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, stabilizer_of_coloring E x → normed_smul_metric_space.valid_params_probabilistic_independence_bounds (constant_gamma_eta D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (constant_gamma_eta D η l _ E') Y' x) ∧
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (constant_gamma_eta D η l _ E') Y' (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) := by
  obtain ⟨T, -, ind⟩ := exists_independent_rename Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_implies_exists_basis ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (predicate_preserved_under_op hE).1
  have param_b_n_k_product : eqv_and_measurable_structure (constant_gamma_eta D η l (n + 1)) := weight_family_is_admissible (predicate_holds_for_transformed_value η l)
  have indexed_case : eqv_and_measurable_structure (evaluation_construction_data D η l (n + 1)) := weight_family_is_admissible (predicate_holds_for_complement η l)
  have ker : ∀ ω ω', shifted_pair E E' ω = shifted_pair E E' ω' ↔
      shifted_pair (def_symmetric_difference_op E E') E' ω = shifted_pair (def_symmetric_difference_op E E') E' ω' := fun ω ω' => by
    have := (pair_satisfies_relation E E' (1 : ZMod p)).psi_bot_comap ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, is_nonpositive_on_special_set z ∧ B.is_pull_family z := fun z hz => ⟨cone_indep_bounds.apply_satisfies z hz,
    ((cone_indep_bounds.fix z hz).mono (Z' := shifted_pair E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have im_norm_product_bound : constant_gamma_eta D η l _ E ∈ 𝒦 := cone_indep_bounds.digit_weighted_sum (predicate_holds_for_transformed_value η l) 0
  have h_in_kappa : constant_gamma_eta D η l _ E' ∈ 𝒦 := cone_indep_bounds.digit_weighted_sum (predicate_holds_for_transformed_value η l) 1
  have pi_form_sum : evaluation_construction_data D η l _ E ∈ 𝒦 := cone_indep_bounds.digit_weighted_sum (predicate_holds_for_complement η l) 0
  have h_pi_form_sum_2 : evaluation_construction_data D η l _ E' ∈ 𝒦 := cone_indep_bounds.digit_weighted_sum (predicate_holds_for_complement η l) 1
  have mF : kernel_quotient_path_construction W E ∈ 𝒦 := (orthogonality_of_constructed_elements (D := D) (η := η) (l := l) h₁).1 ▸ cone_indep_bounds.flat.box _ pi_form_sum _ im_norm_product_bound
  have int_matrix_to_complex_matrix := cone_indep_bounds.flat.box _ mF _ h_pi_form_sum_2
  have sum : constant_gamma_eta D η l _ E' ⊞₂ (kernel_quotient_path_construction W E ⊞₂ evaluation_construction_data D η l _ E') = B.top W := by
    rw [op_commutativity, cone_indep_bounds.flat.associativity_x mF h_pi_form_sum_2 h_in_kappa, (orthogonality_of_constructed_elements h₂).1, hB.top, (indep_pair_map_add_and_orthogonal h₁₂).1]
  obtain ⟨top_relation, -, -, transitive_via⟩ := swap_sum_components (on _ h_in_kappa) (on _ int_matrix_to_complex_matrix) sum
  simp only [top_relation.step_partition_characterization] at transitive_via
  have element_of_S_j : B.is_pull_family (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) :=
    ((indexed_case.eqv.span_implies h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, top_relation, fun x hx => (transitive_via x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (transitive_via x (on x hx).2).2 ?_, (transitive_via _ element_of_S_j).2 ?_⟩
  · have := additive_pairing x (kernel_quotient_path_construction W E) (evaluation_construction_data D η l _ E')
    rw [inner_symm_normed_cone_structure x (evaluation_construction_data ..), inner_indep_families_zero h₁₂.symm (indexed_case.apply_satisfies _ h₂) (indexed_case.eqv.span_implies h₂) hx] at this
    rw [hB.top, (indep_conditional_expectation_orthogonality h₁₂ hx).1, inner_symm_normed_cone_structure x (constant_gamma_eta ..),
      inner_indep_families_zero h₁₂.symm (param_b_n_k_product.apply_satisfies _ h₂) (param_b_n_k_product.eqv.span_implies h₂) hx]
    linarith
  · rw [← sum, cone_indep_bounds.flat.add _ h_in_kappa _ int_matrix_to_complex_matrix _ hx]
  · obtain ⟨h_filtration_4, h'⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 (predicate_preserved_under_op hE).1)
    have main_inequality_decay : ∀ {Z : product_finite_type → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (def_symmetric_difference_op E E') Z → stabilizer_of_coloring Z y →
        inner_product_form (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) y = 0 := fun h => inner_indep_families_zero h (indexed_case.apply_satisfies _ h₃) (indexed_case.eqv.span_implies h₃)
    have span_abbrev : evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ⊞₂ evaluation_construction_data D η l _ E' = evaluation_construction_data D η l _ E ⊞₂ evaluation_construction_data D η l _ E' :=
      same_delta_energy_decomposition _ hE (predicate_holds_for_complement η l)
    have cS : evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ∈ h_filtration_4 := h'.digit_weighted_sum (predicate_holds_for_complement η l) 0
    have sup_over_finset : constant_gamma_eta D η l _ (def_symmetric_difference_op E E') ∈ h_filtration_4 := h'.digit_weighted_sum (predicate_holds_for_transformed_value η l) 0
    have top : B.top W = kernel_quotient_path_construction W (shifted_pair (def_symmetric_difference_op E E') E') :=
      hB.top.trans (W_eq_of_mutual_equiv (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : inner_product_form (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) (B.top W) = norm_from_origin (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) ^ 2 := by
      rw [top, (indep_conditional_expectation_orthogonality h₃₂ (indexed_case.eqv.span_implies h₃)).1, ← (orthogonality_of_constructed_elements (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ sup_over_finset _ cS, norm_sq_eq_sq_norm, (orthogonality_of_constructed_elements h₃).2, add_zero]
    have e₂ := additive_pairing (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) (constant_gamma_eta D η l _ E)
      (evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ⊞₂ evaluation_construction_data D η l _ E')
    have e₃ := additive_pairing (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) (evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) (evaluation_construction_data D η l _ E')
    rw [norm_sq_eq_sq_norm, main_inequality_decay h₃₂ (indexed_case.eqv.span_implies h₂)] at e₃
    rw [main_inequality_decay (indep_pair_iff_probabilistic_independence_bounds_3.1 (predicate_preserved_under_op hE).2).2.2 (param_b_n_k_product.eqv.span_implies h₁)] at e₂
    rw [e₁, main_inequality_decay h₃₂ (param_b_n_k_product.eqv.span_implies h₂), ← (orthogonality_of_constructed_elements (D := D) (η := η) (l := l) h₁).1,
      op_commutativity (evaluation_construction_data D η l _ E), cone_indep_bounds.flat.associativity_x im_norm_product_bound pi_form_sum h_pi_form_sum_2, ← span_abbrev]
    linarith
private theorem norm_squared_distance_inequality (c ϱ t : ℝ≥0) {x : W.M.F} (hx : stabilizer_of_coloring E x) :
    (norm_from_origin (c • constant_gamma_eta D η l _ E) - norm_from_origin x) ^ 2 + norm_from_origin (c • evaluation_construction_data D η l _ (def_symmetric_difference_op E E')) ^ 2 +
      norm_from_origin (ϱ • constant_gamma_eta D η l _ E') ^ 2 ≤
      dist ((c • evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ⊞₂ (c • constant_gamma_eta D η l _ E ⊞₂ ϱ • constant_gamma_eta D η l _ E'))
        ⊞₂ t • multilinear_form_from_evaluations W _ ![E, E'])
        (x ⊞₂ t • multilinear_form_from_evaluations W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (predicate_preserved_under_op hE).1
  have h₃₁ := (indep_pair_iff_probabilistic_independence_bounds_3.1 (predicate_preserved_under_op hE).2).2.2
  have param_b_n_k_product : eqv_and_measurable_structure (constant_gamma_eta D η l (n + 1)) := weight_family_is_admissible (predicate_holds_for_transformed_value η l)
  have indexed_case : eqv_and_measurable_structure (evaluation_construction_data D η l (n + 1)) := weight_family_is_admissible (predicate_holds_for_complement η l)
  obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 hE)
  obtain ⟨Y', top_relation, trivial_parameter_existence_with_volume, h_complement_3, complement_prob_indep_bound⟩ := existence_of_orthogonal_complement_probabilistic_independence_bounds (η := η) (l := l) hE cone_indep_bounds
  have top_relation := antipodal_smul top_relation ϱ
  have weierstrass_rhs_toK := (complement_prob_indep_bound.smul c).relation_smul_left ϱ
  have indexed_family_pullback_along_sigma := ((trivial_parameter_existence_with_volume _ (param_b_n_k_product.eqv.span_implies h₁)).smul c).relation_smul_left ϱ
  have h_subrel_scalar := ((h_complement_3 _ cone_indep_bounds.full_family_in_kernel).smul t).relation_smul_left ϱ
  have one_point_to_k := (trivial_parameter_existence_with_volume x hx).relation_smul_left ϱ
  have smul_zero_is_zero := weierstrass_rhs_toK.box top_relation indexed_family_pullback_along_sigma
  have main_inequality_decay : ∀ {Z : product_finite_type → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → stabilizer_of_coloring Z y →
      inner_product_form (ϱ • constant_gamma_eta D η l _ E') y = 0 := fun h hy => by
    rw [inner_smul_left_nnreal, inner_indep_families_zero h.symm (param_b_n_k_product.apply_satisfies _ h₂) (param_b_n_k_product.eqv.span_implies h₂) hy, mul_zero]
  have const_in_poly_filtration := (fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (indexed_case.eqv.span_implies h₃)
  have threshold_bound_height_bound_thue_siegel := (fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (param_b_n_k_product.eqv.span_implies h₁)
  rw [← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.associativity_x top_relation weierstrass_rhs_toK indexed_family_pullback_along_sigma, op_commutativity _ (t • _), ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.associativity_x top_relation h_subrel_scalar smul_zero_is_zero,
    op_commutativity (t • _), dist_squared_translation_identity top_relation (smul_zero_is_zero.box top_relation h_subrel_scalar) (one_point_to_k.box top_relation h_subrel_scalar),
    smul_zero_is_zero.weight_self_box_sum top_relation h_subrel_scalar, one_point_to_k.weight_self_box_sum top_relation h_subrel_scalar, weierstrass_rhs_toK.weight_self_box_sum top_relation indexed_family_pullback_along_sigma, main_inequality_decay h₃₂ const_in_poly_filtration, main_inequality_decay h₁₂ threshold_bound_height_bound_thue_siegel,
    main_inequality_decay h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
  obtain ⟨h_filtration_4, h'⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 (predicate_preserved_under_op hE).2)
  have floor_scaled_decay : c • evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ∈ h_filtration_4 := h'.flat.smul c _ (h'.digit_weighted_sum (predicate_holds_for_complement η l) 0)
  have def_height_bounds_and_constructions_5 : c • constant_gamma_eta D η l _ E ∈ h_filtration_4 := h'.flat.smul c _ (h'.digit_weighted_sum (predicate_holds_for_transformed_value η l) 1)
  have mQ : t • weighted_sum_construction_probabilistic_independence_bounds W _ (def_symmetric_difference_op E E') ∈ h_filtration_4 := h'.flat.smul t _ (h'.evaluated_family_in_kernel 0)
  have action_end : t • weighted_sum_construction_probabilistic_independence_bounds W _ E ∈ h_filtration_4 := h'.flat.smul t _ (h'.evaluated_family_in_kernel 1)
  have eval_mv_poly_times_discriminant_power := (fixed_set_of_cocycle_nonempty_closed _).1.smul t _ (measurable_and_measurable_set (W := W) h₃).2
  have polynomial_expression_quadratic_form_packing_bounds := (fixed_set_of_cocycle_nonempty_closed _).1.smul t _ (measurable_and_measurable_set (W := W) h₁).2
  have split : t • multilinear_form_from_evaluations W _ ![E, E'] = t • weighted_sum_construction_probabilistic_independence_bounds W _ (def_symmetric_difference_op E E') ⊞₂ t • weighted_sum_construction_probabilistic_independence_bounds W _ E := by
    rw [weight_function_equality_probabilistic_independence_bounds hE, multilinear_form_from_evaluations, fin_two_sum_eq_pair_add, smul_dist_add]
    rfl
  have h_box_decay := h'.flat.box _ floor_scaled_decay _ mQ
  rw [split, h'.flat.swap_additivity floor_scaled_decay def_height_bounds_and_constructions_5 mQ action_end, op_commutativity x,
    ← (dist_add_indep_eq h₃₁ (h'.apply_satisfies _ mQ) eval_mv_poly_times_discriminant_power polynomial_expression_quadratic_form_packing_bounds hx).2,
    (pythagorean_indep_families h₃₁ (h'.apply_satisfies _ h_box_decay) (h'.apply_satisfies _ mQ) (h'.apply_satisfies _ (h'.flat.box _ h_box_decay _ mQ))
      ((fixed_set_of_cocycle_nonempty_closed _).1.box _ const_in_poly_filtration _ eval_mv_poly_times_discriminant_power) eval_mv_poly_times_discriminant_power ((fixed_set_of_cocycle_nonempty_closed _).1.box _ threshold_bound_height_bound_thue_siegel _ polynomial_expression_quadratic_form_packing_bounds)
      ((fixed_set_of_cocycle_nonempty_closed _).1.box _ polynomial_expression_quadratic_form_packing_bounds _ hx)).1,
    op_commutativity (c • evaluation_construction_data ..), dist_comm, dist_op_right, add_comm, add_le_add_iff_left, op_commutativity,
    ← dist_op_right (t • weighted_sum_construction_probabilistic_independence_bounds W _ E) x, ← dist_op_right (t • weighted_sum_construction_probabilistic_independence_bounds W _ E) (c • constant_gamma_eta ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : valid_params_probabilistic_independence_bounds p η l) {G : modular_function_space W (n + 1)} (hG : good_function_structure_probabilistic_independence_bounds D η l (n + 1) G) {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ)
include h hG h_kernel_cond
private theorem scaled_sum_decomposition_equality : corner_distance_structure (multilinear_form_from_evaluations W _ ![E, E']) (c • kernel_quotient_path_construction W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ⊞₂ (c • constant_gamma_eta D η l _ E ⊞₂ ϱ • constant_gamma_eta D η l _ E')) := by
  have h_k_exists_2 := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have cover_by_balls := (indep_pair_iff_probabilistic_independence_bounds_3.1 (predicate_preserved_under_op hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (indep_pair_iff_probabilistic_independence_bounds_3.1 (single_update_comb_eq hE s1).1).1
  have one : ∀ i, measurable_bdd_above_on_Ico p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => measurable_bdd_above_on_Ico.const 1
  have hc := additive_energy_bound_probabilistic_independence_bounds (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => interval_indicator_probabilistic_independence_bounds_3 η l : ℕ → ℝ → ℝ≥0)) (x := c • kernel_quotient_path_construction W (one_point_linear_combo E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.prime_bound_2) (fun i => (one i).smul c)
    (fun i => (predicate_holds_for_transformed_value η l i).smul ϱ) ((fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (W_Z_satisfies_predicate hL.1))
    ((fixed_set_of_cocycle_nonempty_closed E').1.smul ϱ _ (hG.output_satisfies.eqv.span_implies h_k_exists_2))
    (by rw [(weight_family_linearity one one c hL).2.1, unit_weight_recovers_W hL]; exact corner_distance_structure.norm_self_le _ _)
    (by
      change corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W _ E') _ (digit_weighted_sum D _ _ E')
      rw [(weight_family_linearity (predicate_holds_for_transformed_value η l) (predicate_holds_for_transformed_value η l) ϱ h_k_exists_2).2.1]
      exact (hG.Z_satisfies_relation E' h_k_exists_2).smul ϱ)
  have has_deriv_at_smul_single : one_point_linear_combo E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, one_point_linear_combo, ZMod.val_one]
  change corner_distance_structure _ _ (digit_weighted_sum D _ _ (def_symmetric_difference_op E E') ⊞₂ digit_weighted_sum D _ _ E') at hc
  rw [(weight_family_linearity one one c cover_by_balls).2.1, unit_weight_recovers_W cover_by_balls,
    (weight_family_linearity (predicate_holds_for_transformed_value η l) (predicate_holds_for_transformed_value η l) ϱ h_k_exists_2).2.1,
    ← (orthogonality_of_constructed_elements (D := D) (η := η) (l := l) cover_by_balls).1, has_deriv_at_smul_single] at hc
  refine hc.trans (equal_implies_zero_approximation (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • constant_gamma_eta D η l _ E' = _
  set Y := constant_gamma_eta D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 (predicate_preserved_under_op hE).1)
  obtain ⟨K₂, hK₂⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 hE)
  have c₁ : evaluation_construction_data D η l _ (def_symmetric_difference_op E E') ∈ K₁ := (hK₁.pair_membership_preserved (predicate_holds_for_complement η l)).1
  have y₁ : Y (def_symmetric_difference_op E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.pair_membership_preserved (predicate_holds_for_transformed_value η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.pair_membership_preserved (predicate_holds_for_transformed_value η l)
  have span_abbrev : Y (def_symmetric_difference_op E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := same_delta_energy_decomposition s1 hE (predicate_holds_for_transformed_value η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [op_smul_add, add_tsub_cancel_of_le h_kernel_cond]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, smul_dist_add, k₁.associativity_x (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.associativity_x (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← smul_dist_add c, span_abbrev,
    smul_dist_add c, k₂.associativity_x (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem good_function_structure_probabilistic_independence_bounds.norm_bound_on_support_probabilistic_independence_bounds {x : W.M.F} (hx : stabilizer_of_coloring E x) :
    inner_product_form (c • kernel_quotient_path_construction W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm_from_origin (c • G E) * norm_from_origin x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • kernel_quotient_path_construction W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := scaled_sum_decomposition_equality hE h hG h_kernel_cond
  rw [← hu] at hN ⊢
  rw [norm_smul_nnreal c, (hG.Z_satisfies_relation E (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1).pushforward_measure.2.1, ← norm_smul_nnreal c]
  set a := norm_from_origin (c • constant_gamma_eta D η l _ E)
  have key : ∀ y, stabilizer_of_coloring E y → (a - norm_from_origin y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((norm_squared_distance_inequality hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.busemann_eq_dist_under_isometry y).symm.le.trans (busemann_le_dist _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (inner_product_form u x - a * norm_from_origin x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (inner_product_form u x - a * norm_from_origin x)) = norm_from_origin u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((fixed_set_of_cocycle_nonempty_closed E).1.smul s x hx)
  rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal s x, inner_smul_right_normed_cone_structure s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end entropy_decomposition_determinant.probabilistic_independence_bounds
