module
public import Proofs.sieve_parameter_bounds_2
public import Proofs.schanuel_growth_parameters
public import Proofs.siegel_lemma_parameters
public import Proofs.local_approx_distance

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : bounded_height_framework.schanuel_constants_2.automorphic_data_axioms s n C₀ p)
include h
omit [NeZero p] [W.IsDense] in
theorem _root_.bounded_height_framework.schanuel_constants_2.full_split_at_top_level {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : saturation_set → ZMod q} {E : saturation_set → ZMod m}
    {Q : saturation_set → Fin (q / m)} (hX : Loc X) (hu : Loc (pair_height_add E Q))
    (hpr : probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (gamma_condition W X) (gamma_condition W (pair_height_add E Q)) ≤ 2 * entropy_bound_function s := by
  have back : measurable_wrt (pair_height_add E Q) fun ω => inv_apply_2 E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have exponential_bound_k_bounded_field_degree_framework : E ω = E ω' := by simpa [zmod_lift_roundtrip_sieve_projection_bounds] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [inv_apply_2, exponential_bound_k_bounded_field_degree_framework, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext exponential_bound_k_bounded_field_degree_framework (Fin.ext e)
  have sieve_transfer_to_X : measurable_wrt (fun ω => inv_apply_2 E ω + m * (Q ω : ℕ)) (pair_height_add E Q) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : saturation_set → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [W_eq_of_mutual_equiv (zmod_lift_measurable X) (by main_implication_chain_3_holds_equivalence_block_matrix_properties : measurable_wrt (inv_apply_2 X) X), W_eq_of_mutual_equiv back sieve_transfer_to_X]
  refine close_local_families_distance_bound h.J_at_least_two (hX.pair_relation_base (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) (hu.pair_relation_base sieve_transfer_to_X) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pair_height_add E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m
theorem _root_.bounded_height_framework.schanuel_constants_2.inductive_step_distance_bound_sieve_projection_bounds {T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (h_one_le_rho_2 : ρ ≤ s.lam)
    {X' : saturation_set → ZMod q} {V : saturation_set → ℤ} (hX : proper_analytic_action_data X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (integrality_iff_real_cast : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : saturation_set → ZMod (p ^ n)} (h_exists_26 : proper_analytic_action_data X₀)
    (h_equivariant_approx : probability_x (fun ω => X₀ ω ≠ real_span_lie _ (inv_apply_2 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (hv_exists : proper_analytic_action_data L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ real_span_lie _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, zmod_equidistribution_main s E₀ (inv_apply_2 X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (preserves_truncation V (ρ • T.q j E₀ ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X' V))) (s.lam_eq • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨iterated_ack_right_bound, existence_bound_nat_param⟩ := h.weight_nnratio 4
  obtain ⟨per_vertex_budget, cancellation_mod_three⟩ := h.weight_nnratio 3
  obtain ⟨L, h_basis_ext_2, iL, place_ideal⟩ := exists_uniform_disagreeing (V := real_span_lie (p ^ n) V) hi.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) hv_exists
  obtain ⟨E₀, h_action_data, h_disagreement_bound, h_prob_neq_bound⟩ := exists_uniform_disagreeing (V := real_span_lie (p ^ n) (inv_apply_2 X')) iL.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) h_exists_26
  replace place_ideal := place_ideal.trans h_l0_exists
  replace h_prob_neq_bound := h_prob_neq_bound.trans h_equivariant_approx
  refine ⟨E₀, ⟨h_action_data, h_prob_neq_bound.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := zmod_scaled_shift_preserves_uniform_and_independence hX iL.symm (Z_satisfies_property_with_shift _ _)
  obtain ⟨E'', Q, h_split_prop, h_split_2, split⟩ := splitting_lemma_surjective_hom hle h_val_eq_one ring_homomorphism_composition_special_vectors_and_weights
  replace split := split.trans (by exact_mod_cast h_pow_bound_3)
  have wrap := (exceptional_set_degree_bound hX hi hm).trans integrality_iff_real_cast
  have h_bound_77 := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_split_prop).1
  have uD := (sub_preserves_uniform_and_independence h_bound_77 (h_split_2.mono (array_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _)) (Z_independent_of_itself L)).1
  have bound_on_exponential_expression : probability_x (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (measure_subadditivity_union (outer_measure_subadditive_zmod_encode_decode h_prob_neq_bound place_ideal) (outer_measure_subadditive_zmod_encode_decode split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, real_span_lie] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zmod_lift_roundtrip_sieve_projection_bounds] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have Z_is_equivalence := T.h_eqv_measurable j hj
  have dq := Z_satisfies_relation h.J_at_least_two h.log_card_zmod_p_pow_n_le_J Z_is_equivalence.eqv (iff_not_succ.1 (T.Q_leq_hom_subgroup j hj)) h_action_data uD bound_on_exponential_expression
  have vec_val_fin_to_nat_valued := bounded_height_framework.schanuel_constants_2.full_split_at_top_level (W := W) h hq h_val_eq_one.1 h_split_prop.1 (split.trans (by linarith))
  have cone_membership_divisibility := Z_satisfies_relation h.J_at_least_two h.log_card_zmod_p_pow_n_le_J (T.G_satisfies_property (j + 1) hj).eqv (le_implies_zero_bound (T.G_monotone_in_A (j + 1) hj)) h_basis_ext_2 hE.1
    ((measure_subadditivity_union place_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.lam_eq • gamma_condition W (pair_height_add E'' Q) with hu'
  have e₁ : preserves_truncation (pair_height_add L V) u = preserves_truncation V u := independent_conditional_expectation_coincides h_disagreement_bound (Z_satisfies_property_with_shift _ _)
    (predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable Z_is_equivalence.eqv h_action_data (by main_implication_chain_3_holds_equivalence_block_matrix_properties) ρ) (equivariant_smul_measurable W_is_equiv h_val_eq_one (by main_implication_chain_3_holds_equivalence_block_matrix_properties) _))
  have e₂ : preserves_truncation (pair_height_add L V) u' = preserves_truncation L u' := independent_conditional_expectation_coincides h_split_2 (array_satisfies_property_with_shift _ _)
    (predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable Z_is_equivalence.eqv uD (by main_implication_chain_3_holds_equivalence_block_matrix_properties) ρ) (equivariant_smul_measurable W_is_equiv h_split_prop (array_satisfies_property_with_shift _ _) _))
  have e₃ : preserves_truncation L u' = meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L :=
    nested_pairing_identity (equivariant_smul_preserves_equivariance Z_is_equivalence.eqv ρ) s.lam_eq h_split_prop h_basis_ext_2 (indep_of_measurable_left h_split_2 (array_satisfies_property_with_shift _ _))
  have conjecture_main := Real.le_sqrt_of_sq_le (T.h_nonpositive_field j hj ρ hρ L h_basis_ext_2).2
  have dist_bound_5 : dist u u' ≤ 2 := by
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, h.equals_lam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * entropy_bound_function s) := by
      refine mul_le_mul h_one_le_rho_2 (dq.trans ?_) dist_nonneg h.lam_pos_parameter_bounds_inequalities.le
      have := h.ceiling_of_times_lam.2
      have := entropy_bound_nonneg s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left vec_val_fin_to_nat_valued h.lam_pos_parameter_bounds_inequalities.le
    nlinarith [h.tau_coefficient_quadratic_bound, h.rho_times_defect_at_most_one (ϱ := s.lam) (by linarith [h.lam_pos_parameter_bounds_inequalities]), entropy_bound_nonneg s, h.lam_pos_parameter_bounds_inequalities]
  have h_dist_le_one : dist (s.lam_eq • T.G (j + 1) L) (s.lam_eq • T.G (j + 1) E) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, h.equals_lam]
    refine (mul_le_mul_of_nonneg_left cone_membership_divisibility h.lam_pos_parameter_bounds_inequalities.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.rho_times_defect_at_most_one (ϱ := s.lam) (by linarith [h.lam_pos_parameter_bounds_inequalities])
  have minimizer_stability := (conditional_expectation_is_contraction (pair_height_add L V) u u').trans dist_bound_5
  rw [e₁, e₂, e₃] at minimizer_stability
  linarith [dist_triangle4 (preserves_truncation V u) (meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L) (s.lam_eq • T.G (j + 1) L)
    (s.lam_eq • T.G (j + 1) E), show dist (meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L) (s.lam_eq • T.G (j + 1) L) ≤ _ from conjecture_main]
theorem _root_.bounded_height_framework.schanuel_constants_2.combined_approximation_existence_sieve_projection_bounds {x x' : (saturation_set → ZMod (p ^ n)) → W.M.F} {X Y : saturation_set → ℤ} {Q : ℤ} {E' L₀ : saturation_set → ZMod (p ^ n)} (hx : eqv_and_measurable_structure x)
    (hx' : eqv_and_measurable_structure x') (le : Le x (gamma_condition W)) (hv_exists : proper_analytic_action_data L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ real_span_lie _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_indep_surj : proper_analytic_action_data E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_extend_finite : probability_x (fun ω => E' ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ real_span_lie _ X ω ∨ E₂ ω ≠ real_span_lie _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (preserves_truncation (fun ω => X ω + Q * Y ω) (x (height_inv_real_le_two E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * entropy_bound_function s := by
  obtain ⟨iterated_ack_right_bound, existence_bound_nat_param⟩ := h.weight_nnratio 4
  obtain ⟨per_vertex_budget, cancellation_mod_three⟩ := h.weight_nnratio 3
  set V := fun ω => X ω + Q * Y ω with hV
  have perm_invariant_family_pointwise : measurable_wrt (real_span_lie (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_basis_ext_2, iL, place_ideal⟩ := exists_uniform_disagreeing hi.symm perm_invariant_family_pointwise hv_exists
  replace place_ideal := place_ideal.trans h_l0_exists
  obtain ⟨u₁, i₁⟩ := sub_preserves_uniform_and_independence (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_basis_ext_2 (indep_of_measurable_right iL (array_satisfies_property_with_shift _ _))
    (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  refine ⟨_, E', lin_indep_pair_nonzero u₁ h_indep_surj i₁, ?_, fun E hE => ?_⟩
  · refine (measure_subadditivity_union place_ideal h_extend_finite fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, real_span_lie, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show height_inv_real_le_two (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [height_inv_real_le_two], op_commutativity,
    projection_ignores_independent_summand iL.symm (Z_satisfies_property_with_shift _ _) (hx'.valid_implies_well_formed _ h_indep_surj) (hx'.eqv.span_implies h_indep_surj) ((hx.eqv.span_implies h_basis_ext_2).mono (array_satisfies_property_with_shift _ _))]
  have d₁ := close_to_local_projection_bound h.J_at_least_two h.log_card_zmod_p_pow_n_le_J hx.eqv (le_implies_zero_bound le) h_basis_ext_2 hi.2.1 perm_invariant_family_pointwise place_ideal (by linarith)
  have d₂ := Z_satisfies_relation h.J_at_least_two h.log_card_zmod_p_pow_n_le_J hx.eqv (le_implies_zero_bound le) h_basis_ext_2 hE.1
    ((measure_subadditivity_union place_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (preserves_truncation V (x L)) (x E) (x L)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
