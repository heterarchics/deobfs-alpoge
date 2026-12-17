import Proofs.diophantine_approximation_estimates

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace independent_pair_pythagorean_identities

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem norm_add_distrib (x y : X) : inner_product_def x (x ⊞₂ y) = hermitian_norm x ^ 2 + inner_product_def x y := by
  rw [inner_product_def, norm_add_sq_2, dist_self_add_eq_norm, inner_product_def]; ring

theorem midpoint_distance_to_endpoint (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding x y, norm_add_sq_2, gauss_valuation_smul, bregman_smul_right, dist_symm_normed_cone_structure (x ⊞₂ y) x, norm_add_distrib]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type}

theorem pythagorean_product_of_independent_spaces {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : is_nonpositive_on_special_set a) (hb : is_nonpositive_on_special_set b)
    (hab : is_nonpositive_on_special_set (a ⊞₂ b)) (fa : stabilizer_of_fixed_point Z a) (fb : stabilizer_of_fixed_point Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : stabilizer_of_fixed_point Z' y) (hy' : stabilizer_of_fixed_point Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ inner_product_def (x ⊞₂ y) (x' ⊞₂ y') = inner_product_def x x' + inner_product_def y y' := by
  obtain ⟨B, hB, hB'⟩ := h.indep_exists_block
  have flat := cone_span_is_submonoid a b
  refine (pythagorean_convex_set (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.sqrt_2 hB') (hy'.sqrt_2 hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨preserved_under_nonneg_combination ha hb hab (fun q hq => ⟨ha.inner_prod_null_atom (fa.fixes_implies_periodic h.1) hq, hb.inner_prod_null_atom (fb.fixes_implies_periodic h.1) hq⟩) c d,
    (ball_nonempty_closed B).1.box _ ((ball_nonempty_closed B).1.smul c _ (fa.on hB)) _ ((ball_nonempty_closed B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem independent_pair_negation_symmetry {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => -E₂ ω) (linear_form_shift E₁ E₂ 0)) := by
  have := independent_family_measure.measurable_comp_equiv h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [linear_form_shift, computable_pair_computable_function_closure_5_2]

theorem independent_pair_symmetric_transformations {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₂ (linear_form_shift E₁ E₂ (-1))) ∧ proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (linear_form_shift E₁ E₂ 0) (linear_form_shift E₁ E₂ (-1))) := by
  obtain ⟨h_prob_indep_4, sum_problem_instance_parameters, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (shift_invariant_data.combined_seq_pair_property h (-1))
  obtain ⟨pi_pow_mem_A, indA⟩ := renaming_stabilizer_and_projections.shift sum_problem_instance_parameters ind.symm fun c => c
  have e : (fun ω => E₂ ω + linear_form_shift E₁ E₂ (-1) ω) = linear_form_shift E₁ E₂ 0 := funext fun ω => by simp [linear_form_shift]
  rw [e] at pi_pow_mem_A indA
  exact ⟨indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨sum_problem_instance_parameters, h_prob_indep_4, ind.symm⟩, indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨pi_pow_mem_A, h_prob_indep_4, indA⟩⟩

variable (T : bounded_computable_fn W n l η)

theorem midpoint_composition_in_independent_case (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : eqv_and_measurable_structure fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (u_le_u_sq : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (σ : ℤ) :
    span_single T j E₁ E₂ 0 ⊞₂ span_single T j E₁ E₂ (-1) =
      epsilon_bound_lo η l • ((T.G (j + 1) (linear_form_shift E₁ E₂ σ) ⊞₂ T.G j (linear_form_shift E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (product_finite_type → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := linear_form_shift E₁ E₂ 0
  set B := linear_form_shift E₁ E₂ (-1)
  obtain ⟨hb_applied, hAB⟩ := independent_pair_symmetric_transformations hE
  obtain ⟨u₁, sum_problem_instance_parameters, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  obtain ⟨pi_pow_mem_A, h_prob_indep_4, h_prob_indep_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (independent_pair_negation_symmetry hE)
    rw [T.g_negation_symmetry j hj.le E₂ sum_problem_instance_parameters] at this
    rw [add2_comm, ← this, add2_comm]
    congr 2
    funext ω
    simp [B, linear_form_shift]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ hb_applied
    rw [add2_comm, ← this, add2_comm]
    congr 2
    funext ω
    simp [A, linear_form_shift]
  have h₂ := (pythagorean_independent_families h_prob_indep_2 ((T.S_G_is (j + 1) hj).phi_satisfies_property A pi_pow_mem_A) ((T.S_G_is j hj.le).phi_satisfies_property A pi_pow_mem_A) (hU.phi_satisfies_property A pi_pow_mem_A)
    ((T.S_G_is (j + 1) hj).eqv.holds_operator_norm_indicator_properties pi_pow_mem_A) ((T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties pi_pow_mem_A) ((T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties h_prob_indep_4)
    ((T.S_G_is (j + 1) hj).eqv.holds_operator_norm_indicator_properties h_prob_indep_4)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← u_le_u_sq _ _ hb_applied]
    congr 2
    funext ω
    simp [A, linear_form_shift]
  have step : ∀ t : ℤ, U (linear_form_shift E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (linear_form_shift E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← u_le_u_sq _ _ (shift_invariant_data.combined_seq_pair_property hE t)]
    congr 2
    funext ω
    simp [linear_form_shift]; ring
  have shift : ∀ m : ℤ, U (linear_form_shift E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (linear_form_shift E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [span_single, symmetry_extension.approximation_step_frobenius_approximation_convergence, symmetry_extension.T_at_one_equals_G]
  rw [← smul_sup_2, h₀, h₁, add2_comm (T.G (j + 1) B), h₂, add2_comm (T.G j B)]
  change epsilon_bound_lo η l • (U A ⊞₂ U B) = epsilon_bound_lo η l • (U (linear_form_shift E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, add2_comm, hσ]
end Tower

end independent_pair_pythagorean_identities

theorem main_result_main_result_estimates_3 : independent_pair_pythagorean_identities := by
  unfold independent_pair_pythagorean_identities norm_and_distance_identity
  intro cons p _ _ witness_structure_algebraic_independence_closure n j η l S E₁ E₂ σ embed_extended_into_augmented h_continuation hj hE
  obtain ⟨hle, hU, u_le_u_sq⟩ := cons S embed_extended_into_augmented h_continuation hj
  obtain ⟨h_basis_ext_3, sum_problem_instance_parameters, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (shift_invariant_data.combined_seq_pair_property hE σ)
  rw [independent_pair_pythagorean_identities.midpoint_composition_in_independent_case S.T hj hle hU u_le_u_sq hE σ]
  simp only [span_single, symmetry_extension.approximation_step_frobenius_approximation_convergence, symmetry_extension.T_at_one_equals_G]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [embed_extended_into_augmented.eta_lt_quarter, embed_extended_into_augmented.sum_type_cardinality_bound, embed_extended_into_augmented.eta_pos]
  have hw : 0 ≤ eval_option_pl_u η := by linarith [embed_extended_into_augmented.le_eta.1, embed_extended_into_augmented.eta_pos]
  have hN : ((epsilon_bound_lo η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have nonarchimedean_valuation_sum_bound := (S.T.norm_moment_bound (j + 1) hj _ h_basis_ext_3).1
  have nb := (S.T.norm_moment_bound j hj.le _ h_basis_ext_3).1
  have n₀ := (S.T.norm_moment_bound j hj.le _ sum_problem_instance_parameters).1
  have n₁ := (S.T.norm_moment_bound (j + 1) hj _ sum_problem_instance_parameters).1
  have h_mem_sublevel : dist (S.T.G j (linear_form_shift E₁ E₂ σ)) (S.T.G (j + 1) (linear_form_shift E₁ E₂ σ)) ^ 2 = eval_option_pl_u η := by
    simpa [metric_convex_combination] using (S.T.convex_comb_T_G_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ h_basis_ext_3).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = eval_option_pl_u η := by
    simpa [metric_convex_combination] using (S.T.convex_comb_T_G_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ sum_problem_instance_parameters).2.2
  have span := fun x x' y y' : S.W.M.F => independent_pair_pythagorean_identities.pythagorean_product_of_independent_spaces (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.S_G_is (j + 1) hj).phi_satisfies_property _ h_basis_ext_3) ((S.T.S_G_is j hj.le).phi_satisfies_property _ h_basis_ext_3)
    (hU.phi_satisfies_property _ h_basis_ext_3) ((S.T.S_G_is (j + 1) hj).eqv.holds_operator_norm_indicator_properties h_basis_ext_3) ((S.T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties h_basis_ext_3)
  have f₀ := (S.T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters
  have fU := hU.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters
  have hq : scaled_root_parameter η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * eval_option_pl_u η) := by
    rw [scaled_root_parameter, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [smul_distance_invariant, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, independent_pair_pythagorean_identities.norm_add_distrib,
      add2_comm (S.T.G (j + 1) E₂), independent_pair_pythagorean_identities.norm_add_distrib, inner_product_def, inner_product_def, hN, hq, nonarchimedean_valuation_sum_bound, nb, n₀, n₁, dist_comm, h_mem_sublevel, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (epsilon_bound_lo η l), mul_comm (2 : ℝ≥0), ← smul_smul, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, smul_sup_2, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((config_range_nonempty_closed E₂).1.smul 2 _ f₀)).1, independent_pair_pythagorean_identities.midpoint_distance_to_endpoint,
      add2_comm (S.T.G (j + 1) E₂), independent_pair_pythagorean_identities.midpoint_distance_to_endpoint, hN, dist_comm, h_mem_sublevel, d₀]
    ring
end bounded_height_framework_2.E.main_result_estimates
