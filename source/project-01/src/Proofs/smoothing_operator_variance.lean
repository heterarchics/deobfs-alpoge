module

public import Proofs.convolution_mf_constructions
import Proofs.truncated_indicator_decomposition
import Proofs.zmod_gauss_swap_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem invariance_under_unit_matrix_transform {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : m_f_from_family W n (fun α => linear_map_preserves_reduction (g α) E) = m_f_from_family W n E ∧
      m_f_from_family W n E = box_finset_sum (Finset.range n) fun i => algebraic_zeros_property W fun ω α => subgroup_map p i (E α ω) :=
  ⟨(unit_matrix_transform_preserves_equivalence E hg).eval_generator hE, joint_sigma_eq_sup_of_truncations hE⟩
theorem existence_of_dual_with_bounded_properties {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) {B : partition_block}
    (hB : B.Is fun ω α => E α ω) : ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (m_f_from_family W n E) h_dense_subspace ∧ (is_nonpositive_on_special_set (m_f_from_family W n E) ∧ B.is_pull_family (m_f_from_family W n E)) ∧
      (is_nonpositive_on_special_set h_dense_subspace ∧ B.is_pull_family h_dense_subspace) ∧ (∀ y, B.exists_nonvanishing_homogeneous W y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (m_f_from_family W n E) h_dense_subspace y) ∧
      ∀ i < n, ∀ y, stabilizer_of_fixed_point (fun ω α => zmod_digit_extraction p i (E α ω)) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (m_f_from_family W n E) h_dense_subspace y :=
  free_complement_decomposition hE hB
theorem fin2_decompose {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ (n + 1))} (hE : proper_analytic_action_data fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, measurable_bdd_above_condition p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, stabilizer_of_fixed_point (linear_map_preserves_reduction (g α) E) (x α))
    (h : ∀ α, witt_congruence_pair (taylor_expand_map W (n + 1) (linear_map_preserves_reduction (g α) E)) (x α) (digit_weighted_sum D (n + 1) (γ α) (linear_map_preserves_reduction (g α) E))) (hp : 3 ≤ p) :
    witt_congruence_pair (m_f_from_family W (n + 1) E) (box_finset_sum Finset.univ x) (box_finset_sum Finset.univ fun α =>
      box_finset_sum (Finset.range (n + 1)) fun i => D.convolution_identity_D (γ α i) (mod_p_truncated_combination i (g α) E)) := by
  have e : ∀ α, (box_finset_sum (Finset.range (n + 1)) fun i => D.convolution_identity_D (γ α i) (mod_p_truncated_combination i (g α) E)) =
      digit_weighted_sum D (n + 1) (γ α) (decode_witt_vector_to_tuple (g α) E) :=
    fun α => finsum_congr_probabilistic_independence_bounds fun i hi => by rw [truncation_composes_with_decode _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using cond_exp_transfer_via_unit_matrix hE hg hγ hx h hp
theorem equivalence_invariant_under_embedding {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : stabilizer_of_fixed_point (fun ω β => E (i β) ω) x) (hy : stabilizer_of_fixed_point (fun ω β => E (i β) ω) y) :
    witt_congruence_pair (m_f_from_family W n E) x y ↔ witt_congruence_pair (m_f_from_family W n (E ∘ i)) x y := by
  rw [witt_congruence_pair, witt_congruence_pair, cond_exp_invariant_under_embedding hE i hx hy]
theorem main_variance_bound_with_integral (h : sieve_parameter_conditions p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bdd_above_condition p γ) {q y : reduction_structure_residue_map_module_structure W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (squared_norm_equals_ev_norm_sq : ∀ L, proper_analytic_action_data L → witt_congruence_pair (taylor_expand_map W (j + 1) L) (q L) (bound_sum_involving_T6 D η l j ϱ γ L))
    (ny : ∀ L, proper_analytic_action_data L → witt_congruence_pair (taylor_expand_map W (j + 1) L) (y L) (bound_sum_involving_T6 D η l j ϱ 0 L)) {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))}
    (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    hermitian_norm (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * eval_option_pl_u η) + ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂inverse_density_measure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * eval_option_pl_u η) + ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂inverse_density_measure p ≤
        hermitian_norm (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      witt_congruence_pair (m_f_from_family W (j + 1) ![E₁, E₂]) (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • lifted_convolution_mf D η l j E₁ E₂ ⊞₂ weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, is_nonpositive_on_special_set (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s ⊞₂ t • m_f_from_family W (j + 1) ![E₁, E₂])) :=
  main_upper_lower_bound hE h hγ hq hy squared_norm_equals_ev_norm_sq ny C s
theorem good_basis_data.smoothing_operator_identity (h : sieve_parameter_conditions p η l) {j : ℕ} {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G) {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ)
    {E : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : closed_under W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := integer_module_rank_bound (ZMod (p ^ j)) hE.1
  have h_k_exists_2 : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, indep_reindexed⟩ := ind.symm.shear_map hE fun a => Equiv.addRight a
  change proper_analytic_action_data fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at indep_reindexed
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.Z_equiv.eqv g E hE]
  have fix := fun L hL => hG.Z_equiv.eqv.holds_operator_norm_indicator_properties (E := L) hL
  rw [equals_shift eqv c h_k_exists_2]
  obtain ⟨mem, sq, -, -, close⟩ := projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed E).1 (config_range_nonempty_closed E).2 (ϱ • G E' ⊞₂ c • algebraic_zeros_property W fun ω => E ω + E' ω)
  have upper : hermitian_norm (proj_onto_config_range E (ϱ • G E' ⊞₂ c • algebraic_zeros_property W fun ω => E ω + E' ω)) ^ 2 ≤
      hermitian_norm (c • G E) * hermitian_norm (proj_onto_config_range E (ϱ • G E' ⊞₂ c • algebraic_zeros_property W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.inner_product_bound_probabilistic_independence_bounds h_k_exists_2 h h_kernel_cond mem
      rwa [add2_comm (c • _)] at this
    | zero =>
      have zero : ∀ L, proper_analytic_action_data L → G L = 0 := fun L hL => norm_eq_zero_iff_normed_cone_structure.1 (by simpa using hG.rep_norm_squared h hL)
      have zero' : algebraic_zeros_property W (fun ω => E ω + E' ω) = 0 := by rw [← weighted_measure_ones_equals_plain (D := D) hL]; exact finsum_empty_is_zero _
      rw [zero E' h₂, zero E hE, zero', normed_smul_metric_space.norm_smul_zero, normed_smul_metric_space.norm_smul_zero, infop_zero_right, inner_zero_right_normed_cone_structure_2, norm_zero_normed_cone_structure_2, zero_mul]
  have lower : hermitian_norm (c • G E) ^ 2 ≤ inner_product_def (ϱ • G E' ⊞₂ c • algebraic_zeros_property W fun ω => E ω + E' ω) (c • G E) := by
    have indexed_case : eqv_and_measurable_structure (construction_data_bounded_families_cusp_forms D η l j) := weighted_measure_well_defined fun _ => (measurable_bdd_above_condition.const 1).sub_2 (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1
    have pointwise_family_implies_global := (config_range_nonempty_closed _).1.smul c _ (indexed_case.eqv.holds_operator_norm_indicator_properties hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le h_kernel_cond, ← translation_additivity, ← translation_additivity, ← smul_sup_2, ← smul_sup_2, hG.flat E E' h_k_exists_2]
    rw [← (hG.fin_disjoint_extension h hL).1, smul_sup_2, (isometry_and_assoc_independent indep_reindexed.symm ((hG.Z_equiv.phi_satisfies_property _ h₂).smul ϱ)
      ((config_range_nonempty_closed _).1.smul ϱ _ (fix _ h₂)) ((config_range_nonempty_closed _).1.smul c _ (fix _ hL)) pointwise_family_implies_global).2, add2_comm (ϱ • _), flat, dist_symm_normed_cone_structure]
    have pos : ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_2 u → 0 ≤ inner_product_def (c • G E) u := fun u hu => by
      rw [bregman_smul_left]
      exact mul_nonneg c.2 (nonneg_pairing_probabilistic_independence_bounds_2 hG.Z_equiv hG.flat hE hu)
    have e₁ := inner_add_le_right (c • G E) (c • G E ⊞₂ ϱ • G E') (c • construction_data_bounded_families_cusp_forms D η l j fun ω => E ω + E' ω)
    have e₂ := inner_add_le_right (c • G E) (c • G E) (ϱ • G E')
    rw [dist_self_eq_norm_sq] at e₂
    linarith [pos _ (pointwise_family_implies_global.satisfies_loc_implies_periodic hL.1), pos _ (((config_range_nonempty_closed _).1.smul ϱ _ (fix _ h₂)).satisfies_loc_implies_periodic h₂.1)]
  have := close _ ((config_range_nonempty_closed E).1.smul c _ (fix E hE))
  rw [proj_onto_config_range] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (hermitian_norm (c • G E) - hermitian_norm (proj {y | stabilizer_of_fixed_point E y} (ϱ • G E' ⊞₂ c • algebraic_zeros_property W fun ω => E ω + E' ω)))]
theorem good_basis_data.lifted_smoothing_identity (h : sieve_parameter_conditions p η l) {j : ℕ} {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G) {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ)
    {E : product_finite_type → ZMod (p ^ (j + 1))} {E' : product_finite_type → ZMod (p ^ j)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) :
    proj_onto_config_range E (c • algebraic_zeros_property W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • lift_one_plus G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have split : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ E) (zmod_divide_by_p p j ∘ E)) :=
    h₁.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective _ (digit_carry_pair_bijective j)))
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 split
  have back : measurable_wrt E (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ E) (zmod_divide_by_p p j ∘ E)) := fun _ _ e => (digit_carry_pair_bijective j).1 e
  have sieve_transfer_to_X : measurable_wrt (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ E) (zmod_divide_by_p p j ∘ E)) E := fun _ _ e => by simp [e]
  have h_indep_6 : Indep (zmod_digit_extraction p 0 ∘ E) (computable_pair_computable_function_closure_5_2 E' (zmod_divide_by_p p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) sieve_transfer_to_X).shift_assoc ind).2
  have h_pair_independent : Indep (zmod_divide_by_p p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (h_pair_independent.shear_map u₁ fun a => Equiv.addRight a).1
  change proper_analytic_action_data fun ω => (zmod_divide_by_p p j ∘ E) ω + E' ω at hL
  have low : measurable_wrt (fun ω => (zmod_divide_by_p p j ∘ E) ω + E' ω) (computable_pair_computable_function_closure_5_2 E' (zmod_divide_by_p p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have lift_upper_half_plane : algebraic_zeros_property W (fun ω => E ω + up p j (E' ω)) = algebraic_zeros_property W (zmod_digit_extraction p 0 ∘ E) ⊞₂ algebraic_zeros_property W fun ω => (zmod_divide_by_p p j ∘ E) ω + E' ω := by
    rw [← (independent_gaussian_additivity (h_indep_6.mono (fun _ _ e => e) low)).1]
    refine invariant_under_mutual_refinement (fun ω ω' e => (digit_carry_pair_bijective j).1 ?_) fun ω ω' e => ?_
    · simp only [carry_and_digit_on_lifted_element]
      exact e
    · have := congrArg (fun a => (zmod_digit_extraction p 0 a, zmod_divide_by_p p j a)) e
      simp only [carry_and_digit_on_lifted_element] at this
      exact this
  have n₀ := (loc_implies_of_map (W := W) u₀.1).smul c
  have f₀ := (config_range_nonempty_closed _).1.smul c _ (satisfies_probabilistic_independence_bounds_2 (W := W) u₀.1)
  have fL := (config_range_nonempty_closed _).1.smul c _ ((satisfies_probabilistic_independence_bounds_2 (W := W) hL.1).mono low)
  have constraint_function := (config_range_nonempty_closed (computable_pair_computable_function_closure_5_2 E' (zmod_divide_by_p p j ∘ E))).1.smul ϱ _ ((hG.Z_equiv.eqv.holds_operator_norm_indicator_properties h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.Z_equiv.eqv g E hE]
  rw [lift_upper_half_plane, smul_sup_2, ← (isometry_and_assoc_independent h_indep_6 n₀ f₀ fL constraint_function).2, barycenter_well_defined back sieve_transfer_to_X,
    proj_add_independent_left h_indep_6 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((config_range_nonempty_closed _).1.box _ fL _ constraint_function), add2_comm _ (ϱ • _),
    ← equals_shift eqv c (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨u₁, h₂, h_pair_independent⟩), hG.smoothing_operator_identity h h_kernel_cond u₁, lift_one_plus, smul_sup_2]

end entropy_decomposition_determinant.probabilistic_independence_bounds
