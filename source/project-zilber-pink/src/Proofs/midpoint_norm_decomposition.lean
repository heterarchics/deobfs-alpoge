import Proofs.diophantine_approximation_estimates

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace independent_pair_pythagorean_identities

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem bilinear_addition_formula (x y : X) : fin_sum_inclusion x (x ⊞₂ y) = p_adic_norm_formula x ^ 2 + fin_sum_inclusion x y := by
  rw [fin_sum_inclusion, norm_sq_expansion, dist_op_right, fin_sum_inclusion]; ring

theorem midpoint_distance_to_endpoint (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure x y, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric (x ⊞₂ y) x, bilinear_addition_formula]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type}

theorem pythagorean_product_of_independent_spaces {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : is_nonpositive_on_special_set a) (hb : is_nonpositive_on_special_set b)
    (hab : is_nonpositive_on_special_set (a ⊞₂ b)) (fa : stabilizer_of_coloring Z a) (fb : stabilizer_of_coloring Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ fin_sum_inclusion (x ⊞₂ y) (x' ⊞₂ y') = fin_sum_inclusion x x' + fin_sum_inclusion y y' := by
  obtain ⟨B, hB, hB'⟩ := h.dep_surjective_index
  have flat := convex_hull_of_two_points a b
  refine (pythagorean_set_decomposition (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.identity_lift_in_equivalence_class hB') (hy'.identity_lift_in_equivalence_class hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨norm_add_nonneg_smul ha hb hab (fun q hq => ⟨ha.inner_normed_atom_zero (fa.field_ext_property_implies h.1) hq, hb.inner_normed_atom_zero (fb.field_ext_property_implies h.1) hq⟩) c d,
    (bounded_fixed_set_nonempty_closed B).1.box _ ((bounded_fixed_set_nonempty_closed B).1.smul c _ (fa.on hB)) _ ((bounded_fixed_set_nonempty_closed B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem independent_pair_negation_symmetry {E₁ E₂ : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    proper_analytic_action_data (pair_height_add (fun ω => -E₂ ω) (height_inv_real_le_two E₁ E₂ 0)) := by
  have := independent_family_measure.equiv_preserves_valid_config h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [height_inv_real_le_two, pair_height_add]

theorem independent_pair_symmetric_transformations {E₁ E₂ : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    proper_analytic_action_data (pair_height_add E₂ (height_inv_real_le_two E₁ E₂ (-1))) ∧ proper_analytic_action_data (pair_height_add (height_inv_real_le_two E₁ E₂ 0) (height_inv_real_le_two E₁ E₂ (-1))) := by
  obtain ⟨h_prob_indep_16, sum_problem_instance_parameters, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (canonical_submodule_pair.uniformity_scaled_pair h (-1))
  obtain ⟨pi_pow_mem_A, indA⟩ := renaming_stabilizer_and_projections.shift sum_problem_instance_parameters ind.symm fun c => c
  have e : (fun ω => E₂ ω + height_inv_real_le_two E₁ E₂ (-1) ω) = height_inv_real_le_two E₁ E₂ 0 := funext fun ω => by simp [height_inv_real_le_two]
  rw [e] at pi_pow_mem_A indA
  exact ⟨indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨sum_problem_instance_parameters, h_prob_indep_16, ind.symm⟩, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨pi_pow_mem_A, h_prob_indep_16, indA⟩⟩

variable (T : flat_sequence W n l η)

theorem midpoint_composition_in_independent_case (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : eqv_and_measurable_structure fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (u_le_u_sq : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (σ : ℤ) :
    row_update_single T j E₁ E₂ 0 ⊞₂ row_update_single T j E₁ E₂ (-1) =
      epsilon_bound_lo η l • ((T.G (j + 1) (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j (height_inv_real_le_two E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (saturation_set → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := height_inv_real_le_two E₁ E₂ 0
  set B := height_inv_real_le_two E₁ E₂ (-1)
  obtain ⟨hb_applied, hAB⟩ := independent_pair_symmetric_transformations hE
  obtain ⟨u₁, sum_problem_instance_parameters, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨pi_pow_mem_A, h_prob_indep_16, h_prob_indep_11⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (independent_pair_negation_symmetry hE)
    rw [T.g_negation_symmetry j hj.le E₂ sum_problem_instance_parameters] at this
    rw [op_commutativity, ← this, op_commutativity]
    congr 2
    funext ω
    simp [B, height_inv_real_le_two]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ hb_applied
    rw [op_commutativity, ← this, op_commutativity]
    congr 2
    funext ω
    simp [A, height_inv_real_le_two]
  have h₂ := (pythagorean_indep_families h_prob_indep_11 ((T.G_satisfies_property (j + 1) hj).valid_implies_well_formed A pi_pow_mem_A) ((T.G_satisfies_property j hj.le).valid_implies_well_formed A pi_pow_mem_A) (hU.valid_implies_well_formed A pi_pow_mem_A)
    ((T.G_satisfies_property (j + 1) hj).eqv.span_implies pi_pow_mem_A) ((T.G_satisfies_property j hj.le).eqv.span_implies pi_pow_mem_A) ((T.G_satisfies_property j hj.le).eqv.span_implies h_prob_indep_16)
    ((T.G_satisfies_property (j + 1) hj).eqv.span_implies h_prob_indep_16)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← u_le_u_sq _ _ hb_applied]
    congr 2
    funext ω
    simp [A, height_inv_real_le_two]
  have step : ∀ t : ℤ, U (height_inv_real_le_two E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (height_inv_real_le_two E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← u_le_u_sq _ _ (canonical_submodule_pair.uniformity_scaled_pair hE t)]
    congr 2
    funext ω
    simp [height_inv_real_le_two]; ring
  have shift : ∀ m : ℤ, U (height_inv_real_le_two E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (height_inv_real_le_two E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [row_update_single, symmetry_extension.scaled_ker_projection, symmetry_extension.t_operator_at_one]
  rw [← box_equivariant, h₀, h₁, op_commutativity (T.G (j + 1) B), h₂, op_commutativity (T.G j B)]
  change epsilon_bound_lo η l • (U A ⊞₂ U B) = epsilon_bound_lo η l • (U (height_inv_real_le_two E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, op_commutativity, hσ]
end Tower

end independent_pair_pythagorean_identities

theorem main_result_main_result_estimates_3 : independent_pair_pythagorean_identities := by
  unfold independent_pair_pythagorean_identities norm_and_distance_identity
  intro cons p _ _ analytic_continuation_data n j η l S E₁ E₂ σ embed_extended_into_augmented h_continuation hj hE
  obtain ⟨hle, hU, u_le_u_sq⟩ := cons S embed_extended_into_augmented h_continuation hj
  obtain ⟨h_basis_ext_2, sum_problem_instance_parameters, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (canonical_submodule_pair.uniformity_scaled_pair hE σ)
  rw [independent_pair_pythagorean_identities.midpoint_composition_in_independent_case S.T hj hle hU u_le_u_sq hE σ]
  simp only [row_update_single, symmetry_extension.scaled_ker_projection, symmetry_extension.t_operator_at_one]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [embed_extended_into_augmented.eta_lt_quarter, embed_extended_into_augmented.choice_q_H_pi_bound, embed_extended_into_augmented.eta_pos]
  have hw : 0 ≤ log_ratio_expr η := by linarith [embed_extended_into_augmented.le_good_regime_parameter_bounds.1, embed_extended_into_augmented.eta_pos]
  have hN : ((epsilon_bound_lo η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have le_add_dup := (S.T.norm_moment_bound (j + 1) hj _ h_basis_ext_2).1
  have nb := (S.T.norm_moment_bound j hj.le _ h_basis_ext_2).1
  have n₀ := (S.T.norm_moment_bound j hj.le _ sum_problem_instance_parameters).1
  have n₁ := (S.T.norm_moment_bound (j + 1) hj _ sum_problem_instance_parameters).1
  have h_mem_sublevel : dist (S.T.G j (height_inv_real_le_two E₁ E₂ σ)) (S.T.G (j + 1) (height_inv_real_le_two E₁ E₂ σ)) ^ 2 = log_ratio_expr η := by
    simpa [metric_convex_combination] using (S.T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ h_basis_ext_2).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = log_ratio_expr η := by
    simpa [metric_convex_combination] using (S.T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ sum_problem_instance_parameters).2.2
  have span := fun x x' y y' : S.W.M.F => independent_pair_pythagorean_identities.pythagorean_product_of_independent_spaces (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.G_satisfies_property (j + 1) hj).valid_implies_well_formed _ h_basis_ext_2) ((S.T.G_satisfies_property j hj.le).valid_implies_well_formed _ h_basis_ext_2)
    (hU.valid_implies_well_formed _ h_basis_ext_2) ((S.T.G_satisfies_property (j + 1) hj).eqv.span_implies h_basis_ext_2) ((S.T.G_satisfies_property j hj.le).eqv.span_implies h_basis_ext_2)
  have f₀ := (S.T.G_satisfies_property j hj.le).eqv.span_implies sum_problem_instance_parameters
  have fU := hU.eqv.span_implies sum_problem_instance_parameters
  have hq : scaled_root_parameter η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * log_ratio_expr η) := by
    rw [scaled_root_parameter, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [bracket_group_invariant, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, independent_pair_pythagorean_identities.bilinear_addition_formula,
      op_commutativity (S.T.G (j + 1) E₂), independent_pair_pythagorean_identities.bilinear_addition_formula, fin_sum_inclusion, fin_sum_inclusion, hN, hq, le_add_dup, nb, n₀, n₁, dist_comm, h_mem_sublevel, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (epsilon_bound_lo η l), mul_comm (2 : ℝ≥0), ← smul_smul, normed_smul_metric_space.dist_smul_nnreal, box_equivariant, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((fixed_set_of_cocycle_nonempty_closed E₂).1.smul 2 _ f₀)).1, independent_pair_pythagorean_identities.midpoint_distance_to_endpoint,
      op_commutativity (S.T.G (j + 1) E₂), independent_pair_pythagorean_identities.midpoint_distance_to_endpoint, hN, dist_comm, h_mem_sublevel, d₀]
    ring
end bounded_height_framework.E.main_result_estimates
