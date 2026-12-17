module
public import Proofs.valuation_height_cone
public import Proofs.det_truncation_invariance
public import Proofs.cone_decomposition_validity
public import Proofs.cone_set_integrability
public import Proofs.martingale_eval_projection
public import Proofs.lattice_valuation_hom
public import Proofs.lattice_eval_orthogonal
public import Proofs.convex_cone_partial_sums
public import Proofs.coordinate_dependence_reindex
public import Proofs.dense_module_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

theorem measure_of_subset_bounded_by_p {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (μ : ℝ) : combined_subspace U μ ≤ (p : ℝ≥0) := by
  unfold combined_subspace
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem scalar_mult_preserves_condition_scalar_mult_equiv_constructions {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem restricted_family_satisfies_condition {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : antitone_finitely_supported n y) : all_satisfy_predicate n (scalar_multiple_of_set_sequence y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • combined_subspace U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (measure_of_subset_bounded_by_p hUI μ)
  · show y i (m + 1) • combined_subspace U μ ≤ y i m • combined_subspace U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • combined_subspace U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem measure_family_satisfies_condition {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) : all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U)) := by
  intro i
  have hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_unit_satisfies (measurable_real_toNNReal.indicator hU) ⟨p, measure_of_subset_bounded_by_p hUI⟩ le_rfl
  show additive_combinatorics_sieve.decreasing_truncated_sequence_prop n ((r - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact scalar_mult_preserves_condition_scalar_mult_equiv_constructions hb _

variable {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem scalar_action_commutes_with_construction_v {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (g : equiv_relabeling_as_monodromy_matrix) (v : ℤ) :
    g • cone_with_integer_shift S n a Z v = cone_with_integer_shift S n a (loc_action g Z) v := by
  unfold cone_with_integer_shift
  rw [(additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)]
  rfl

theorem scalar_action_commutes_with_construction {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (g : equiv_relabeling_as_monodromy_matrix) :
    g • cone_reversed_coefficients S n a Z = cone_reversed_coefficients S n a (loc_action g Z) := by
  unfold cone_reversed_coefficients
  exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S fun i => ha (Fin.rev i)).eqv g Z one_point_weighted_sum_probabilistic_independence_bounds

theorem scalar_action_commutes_with_construction_v2 {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (g : equiv_relabeling_as_monodromy_matrix) (v : option_int_type) :
    g • cone_family_by_option_int S n a Z v = cone_family_by_option_int S n a (loc_action g Z) v := by
  cases v with
  | none => exact scalar_action_commutes_with_construction S ha one_point_weighted_sum_probabilistic_independence_bounds g
  | some v => exact scalar_action_commutes_with_construction_v S ha one_point_weighted_sum_probabilistic_independence_bounds g v

theorem action_hom_compatibility (g : equiv_relabeling_as_monodromy_matrix) (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η).support_pair s = g • η.support_pair s := by
  rw [martingale_type_via_monotone_linear_growth.hom_app_unit]
  rfl

theorem group_action_invariant_witt_vector_modular_form_construction_2 (g : equiv_relabeling_as_monodromy_matrix) (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (z : W.M.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s (g • z) (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) = martingale_type_via_monotone_linear_growth.lipschitz_extension s z η :=
  martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance η s z (W.act.hom g) (W.log_bound_invariant g Unit)

theorem hom_commutes_with_embedding (g : equiv_relabeling_as_monodromy_matrix) (z : W.M.F) :
    martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z : linear_recurrence_and_polynomial_bounds p W.M) = (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (g • z) : linear_recurrence_and_polynomial_bounds p W.M) :=
  martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => by rw [action_hom_compatibility, martingale_type_via_monotone_linear_growth.principal_projection_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity]

theorem pairing_group_action_invariant_witt_vector_modular_form_construction (g : equiv_relabeling_as_monodromy_matrix) (η η' : linear_recurrence_and_polynomial_bounds p W.M) :
    inner_product_form (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η') = inner_product_form η η' := by
  unfold martingale_type_via_monotone_linear_growth.hom
  exact step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (type_c.hom_preserves_meet_complete_lattice_valuation_rank_3 _ _) η η'

theorem group_action_invariant_witt_vector_modular_form_construction_3 (g : equiv_relabeling_as_monodromy_matrix) (η : linear_recurrence_and_polynomial_bounds p W.M) : norm_from_origin (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) = norm_from_origin η := by
  unfold martingale_type_via_monotone_linear_growth.hom
  exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ η η).2

theorem pairing_embedding_action_identity (g : equiv_relabeling_as_monodromy_matrix) (z : W.M.F) (η : linear_recurrence_and_polynomial_bounds p W.M) :
    inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (g • z) : linear_recurrence_and_polynomial_bounds p W.M) (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) = inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) η := by
  rw [← hom_commutes_with_embedding, pairing_group_action_invariant_witt_vector_modular_form_construction]

theorem pairing_inverse_action_identity (g : equiv_relabeling_as_monodromy_matrix) (u : W.M.F) (η : linear_recurrence_and_polynomial_bounds p W.M) :
    inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u : linear_recurrence_and_polynomial_bounds p W.M) (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) = inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (g⁻¹ • u)) η := by
  rw [← pairing_embedding_action_identity g (g⁻¹ • u) η, smul_inv_smul]

theorem hom_does_not_increase (g : equiv_relabeling_as_monodromy_matrix) (η : linear_recurrence_and_polynomial_bounds p W.M) : (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η).residual_half_max ≤ η.residual_half_max := by
  unfold martingale_type_via_monotone_linear_growth.residual_half_max martingale_type_via_monotone_linear_growth.hom
  refine lintegral_mono fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  exact type_c.hom_decreases_norm _ _ _

theorem invariant_under_group_action_witt_vector_modular_form_construction {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {Z Z' : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {g : equiv_relabeling_as_monodromy_matrix}
    (hg : loc_action g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported n c) {η : linear_recurrence_and_polynomial_bounds p W.M}
    (hη : height_bound_structure_cone_evaluation_bounds_3 S n U Z v₀ c η) : height_bound_structure_cone_evaluation_bounds_3 S n U Z' v₀ c (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) := by
  subst hg
  have h_case : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, antitone_finitely_supported n y → all_satisfy_predicate n (scalar_multiple_of_set_sequence y U) := fun hy => restricted_family_satisfies_condition hU hUI hy
  have hD := hom_does_not_increase g η
  refine ⟨ne_top_of_le_ne_top hη.property_2 hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun sieve_nonzero_cond => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [action_hom_compatibility]
    exact (hη.fix s).smul g
  · rw [pairing_inverse_action_identity g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((independent_family_measure.reindex_is_local I).loc_action g⁻¹))
  · rw [pairing_inverse_action_identity g, show g⁻¹ • B.tag_negate W = (B.move g⁻¹).tag_negate W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [group_action_invariant_witt_vector_modular_form_construction_3]
    exact hη.sq_norm_eq_integral_sq
  · rw [← scalar_action_commutes_with_construction_v S (h_case hy) one_point_weighted_sum_probabilistic_independence_bounds, group_action_invariant_witt_vector_modular_form_construction_2]
    exact hη.con y hy hgy
  · rw [action_hom_compatibility, hη.fib sieve_nonzero_cond, scalar_action_commutes_with_construction_v S (h_case hc) one_point_weighted_sum_probabilistic_independence_bounds]
  · exact (ENNReal.toReal_mono hη.property_2 hD).trans (hη.dg hf)
  · rw [← scalar_action_commutes_with_construction S (measure_family_satisfies_condition hU hUI) one_point_weighted_sum_probabilistic_independence_bounds, ← smul_comm g x, group_action_invariant_witt_vector_modular_form_construction_2]
    exact hη.modulus_growth hf x hx
  · rw [← scalar_action_commutes_with_construction S (h_case hy) one_point_weighted_sum_probabilistic_independence_bounds, group_action_invariant_witt_vector_modular_form_construction_2]
    exact hη.eval_bound_eq hf y hy hfy hgy
  · rw [← scalar_action_commutes_with_construction_v2 S (h_case hy) one_point_weighted_sum_probabilistic_independence_bounds, pairing_embedding_action_identity]
    exact hη.gen hf y hy hfy v
  · rw [action_hom_compatibility, hη.cone_evaluation_bound_2 hi v, scalar_action_commutes_with_construction_v2 S (h_case hc) one_point_weighted_sum_probabilistic_independence_bounds]
  · rw [← scalar_action_commutes_with_construction_v S (h_case hy) one_point_weighted_sum_probabilistic_independence_bounds, group_action_invariant_witt_vector_modular_form_construction_2]
    exact hη.approximate_nondecreasing_prop hi v y hy hgy

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
