module
public import Proofs.sieve_parameter_bounds_2
public import Proofs.schanuel_growth_parameters
public import Proofs.siegel_lemma_parameters
public import Proofs.sieve_approximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : bounded_height_framework.schanuel_constants_2.automorphic_data_axioms s n C₀ p)
  {T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (saturation_set → ZMod q) → W.M.F} (hS : approx_condition_A T j δ yo)
  (hP : equivariant_projection T s j δ q' yo)
  (nilpotent_vector_in_span : ∀ Y : saturation_set → ZMod q', proper_analytic_action_data Y →
    ∃ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP nilpotent_vector_in_span
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_existence_sieve_projection_bounds_3 {Δ : Type} {X₁ : saturation_set → ZMod q} {A : saturation_set → Δ} {Z : saturation_set → ℤ} (hX : proper_analytic_action_data X₁) (hi : Indep X₁ A)
    (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : saturation_set → ZMod q) (E : saturation_set → ZMod (p ^ n)), proper_analytic_action_data X ∧ proper_analytic_action_data E ∧ Indep X (pair_height_add E A) ∧ Indep E (pair_height_add X₁ A) ∧
      dist (yo (coprimality_of_Z_up X₁ fun ω => p * Z ω) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (coprimality_of_Z_up E Z))
        (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (coprimality_of_Z_up E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := integer_module_rank_bound (ZMod q') (hX.1.pair_height_add hi.2.1)
  obtain ⟨E₀, h_disjoint_surj_3, le_distance_bound_with_threshold⟩ := nilpotent_vector_in_span Y hY
  obtain ⟨E, hE, residue_field_alg_instance, base_field_bound⟩ := exists_uniform_disagreeing (V := real_span_lie (p ^ n) (inv_apply_2 Y)) iY (by main_implication_chain_3_holds_equivalence_block_matrix_properties) h_disjoint_surj_3
  have hat := base_field_bound.trans le_distance_bound_with_threshold
  have indep_shifted_pair_5 : Indep X₁ (pair_height_add (pair_height_add E Y) A) := (residue_field_alg_instance.shift_associativity hi).2
  obtain ⟨prob_indep_bound, iX⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -(p * inv_apply_2 Y ω)) hX indep_shifted_pair_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  set X := coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 Y ω) with h_ratio_quantity_eq
  have indep_trans : Indep Y A := indep_of_measurable_left iY (Z_satisfies_property_with_shift _ _)
  have indep_shifted_pair : Indep E (pair_height_add X₁ A) := indep_of_measurable_right residue_field_alg_instance (array_satisfies_property_with_shift _ _)
  obtain ⟨h_independence_witness, -⟩ := zmod_scaled_shift_preserves_uniform_and_independence hY indep_trans one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨h_equidistributed_exists, -⟩ := zmod_scaled_shift_preserves_uniform_and_independence hE (indep_of_measurable_left indep_shifted_pair (Z_satisfies_property_with_shift _ _)) one_point_weighted_sum_probabilistic_independence_bounds
  have wrap := (exceptional_set_degree_bound hY (indep_of_measurable_left indep_trans one_point_weighted_sum_probabilistic_independence_bounds) hm).trans integrality_iff_real_cast
  obtain ⟨iterated_ack_right_bound, existence_bound_nat_param⟩ := h.weight_nnratio 4
  obtain ⟨-, cancellation_mod_three⟩ := h.weight_nnratio 3
  have h_meas_wrt_2 : measurable_wrt (coprimality_of_Z_up Y Z) (pair_height_add (pair_height_add E Y) A) := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq] at e
    simp only [coprimality_of_Z_up, e.1.2, one_point_weighted_sum_probabilistic_independence_bounds ω ω' e.2]
  have h_equidistribution : zmod_equidistribution_main s (coprimality_of_Z_up E Z) (inv_apply_2 (coprimality_of_Z_up Y Z)) := by
    refine ⟨h_equidistributed_exists, (measure_subadditivity_union hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [real_span_lie, not_not] at h₁ h₂ ⊢
    rw [h₂, coprimality_of_Z_up, h₁, Int.cast_add]
  have indep_pair_result_2 := hP X (coprimality_of_Z_up Y Z) (coprimality_of_Z_up E Z) (lin_indep_pair_nonzero prob_indep_bound h_independence_witness (indep_of_measurable_left iX h_meas_wrt_2)) h_equidistribution
  have h_indep_pair_result := hP X Y E (lin_indep_pair_nonzero prob_indep_bound hY (indep_of_measurable_left iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties))) ⟨hE, hat.trans (by linarith)⟩
  have back : (coprimality_of_Z_up X fun ω => p * inv_apply_2 Y ω) = X₁ := funext fun ω => by simp [h_ratio_quantity_eq, coprimality_of_Z_up]
  rw [back] at h_indep_pair_result
  refine ⟨X, E, prob_indep_bound, hE, indep_of_measurable_left iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties), indep_shifted_pair, ?_, h_indep_pair_result⟩
  have u₁ := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [one_point_weighted_sum_probabilistic_independence_bounds ω ω' e]).1
  have sum_problem_instance_parameters := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => p * inv_apply_2 (coprimality_of_Z_up Y Z) ω) prob_indep_bound iX fun ω ω' e => by
    simp only [inv_apply_2, h_meas_wrt_2 ω ω' e]).1
  have up := Z_satisfies_relation h.J_at_least_two hq hS.eqv hS.up u₁ sum_problem_instance_parameters ((density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero hw => kernel_nonzero (by
    simp only [coprimality_of_Z_up, h_ratio_quantity_eq] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2
  have := add_left_lipschitz (yo (coprimality_of_Z_up X₁ fun ω => p * Z ω)) (yo (coprimality_of_Z_up X fun ω => p * inv_apply_2 (coprimality_of_Z_up Y Z) ω))
    (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (coprimality_of_Z_up E Z))
  linarith [dist_triangle (yo (coprimality_of_Z_up X₁ fun ω => p * Z ω) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (coprimality_of_Z_up E Z))
    (yo (coprimality_of_Z_up X fun ω => p * inv_apply_2 (coprimality_of_Z_up Y Z) ω) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (coprimality_of_Z_up E Z))
    (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (coprimality_of_Z_up E Z))]
include hj
theorem _root_.bounded_height_framework.schanuel_constants_2.divisibility_approximation_bound_sieve_projection_bounds_3 {m : ℝ} (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : saturation_set → ZMod q} {V : saturation_set → ℤ} (hX : proper_analytic_action_data X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (coprimality_of_Z_up X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have h_measurable_4 : measurable_wrt (fun ω => V ω / p) V := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  obtain ⟨X, E, -, sub_zero_one, -, residue_field_alg_instance, d₁, d₀⟩ := bounded_height_framework.schanuel_constants_2.approximation_existence_sieve_projection_bounds_3 h hq hS hP nilpotent_vector_in_span hX hi h_measurable_4 small integrality_iff_real_cast
  have joint_condition_transfer : T.G j (coprimality_of_Z_up E fun ω => V ω / p) = T.G j E := by
    refine T.cocycle_well_defined j hj.le _ _ (zmod_scaled_shift_preserves_uniform_and_independence sub_zero_one (indep_of_measurable_left residue_field_alg_instance (Z_satisfies_property_with_shift _ _)) h_measurable_4).1 sub_zero_one fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [coprimality_of_Z_up] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [joint_condition_transfer, div] at d₁
  have Z_is_equivalence := T.G_satisfies_property j hj.le
  have cancel := (dist_add_indep_eq residue_field_alg_instance ((Z_is_equivalence.valid_implies_well_formed E sub_zero_one).smul (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam)) (equivariant_smul_measurable Z_is_equivalence.eqv sub_zero_one (Z_independent_of_itself _) _)
    ((hS.eqv.span_implies (zmod_scaled_shift_preserves_uniform_and_independence hX hi (Z_independent_of_itself V)).1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) ((hS.eqv.span_implies hX).mono (array_satisfies_property_with_shift _ _))).1
  rw [← cancel, op_commutativity _ (yo (coprimality_of_Z_up X₁ V)), op_commutativity _ (yo X₁)]
  linarith [dist_triangle_right (yo (coprimality_of_Z_up X₁ V) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) (yo X₁ ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E)
    (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E)]
theorem _root_.bounded_height_framework.schanuel_constants_2.negation_shift_approximation (integrality_iff_real_cast : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : saturation_set → ZMod q} {E' : saturation_set → ZMod (p ^ n)}
    (hu : proper_analytic_action_data (pair_height_add X₁ E')) : dist (yo (coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 E' ω)) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E')
      (yo X₁ ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, h_indep_surj, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have h_measurable_4 : measurable_wrt (fun ω => -inv_apply_2 E' ω) E' := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  obtain ⟨X, E, prob_indep_bound, sub_zero_one, iX, residue_field_alg_instance, d₁, d₀⟩ := bounded_height_framework.schanuel_constants_2.approximation_existence_sieve_projection_bounds_3 h hq hS hP nilpotent_vector_in_span hX hi h_measurable_4
    (m := (p : ℝ) ^ n) (fun ω => by simpa using zmod_lift_abs_le_q E' ω) integrality_iff_real_cast
  simp only [mul_neg] at d₁
  set R := epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam
  have Z_is_equivalence := T.G_satisfies_property j hj.le
  have h_indep_18 : Indep E E' := indep_of_measurable_left residue_field_alg_instance (Z_satisfies_property_with_shift _ _)
  obtain ⟨uD, total_index_bound⟩ := zmod_scaled_shift_preserves_uniform_and_independence sub_zero_one h_indep_18 h_measurable_4
  have norm_squared_bound : ∀ {L}, proper_analytic_action_data L → is_nonpositive_on_special_set (R • T.G j L) := fun hL => (Z_is_equivalence.valid_implies_well_formed _ hL).smul R
  have constraint_function : ∀ {L}, proper_analytic_action_data L → stabilizer_of_coloring L (R • T.G j L) := fun hL => equivariant_smul_measurable Z_is_equivalence.eqv hL (Z_independent_of_itself _) R
  have flat : R • T.G j (coprimality_of_Z_up E fun ω => -inv_apply_2 E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.h_le_refl j hj.le _ _ (lin_indep_pair_nonzero uD h_indep_surj total_index_bound)
    rw [show (fun ω => coprimality_of_Z_up E (fun ω => -inv_apply_2 E' ω) ω + E' ω) = E from funext fun ω => by simp [coprimality_of_Z_up, zmod_lift_roundtrip_sieve_projection_bounds]] at this
    rw [← box_equivariant, ← box_equivariant, this]
  have move : ∀ {X₂ : saturation_set → ZMod q}, proper_analytic_action_data X₂ → Indep E (pair_height_add X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (coprimality_of_Z_up E fun ω => -inv_apply_2 E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} sum_problem_instance_parameters i₂ => by
    have successor_x := (hS.eqv.span_implies sum_problem_instance_parameters).mono (array_satisfies_property_with_shift X₂ E')
    have fb := (constraint_function h_indep_surj).mono (Z_satisfies_property_with_shift X₂ E')
    have i₃ := (zmod_scaled_shift_preserves_uniform_and_independence sub_zero_one i₂ (measurable_transitivity h_measurable_4 (Z_satisfies_property_with_shift _ _))).2
    constructor
    · rw [op_commutativity (yo X₂), ← (dist_add_indep_eq i₃ (norm_squared_bound uD) (constraint_function uD) successor_x fb).2, independent_free_convolution_associativity i₃ (norm_squared_bound uD) (constraint_function uD) successor_x fb, flat,
        independent_free_convolution_associativity i₂ (norm_squared_bound sub_zero_one) (constraint_function sub_zero_one) successor_x fb]
    · rw [op_commutativity (yo X₂), ← (dist_add_indep_eq i₂ (norm_squared_bound sub_zero_one) (constraint_function sub_zero_one) successor_x fb).2]
  have u₁ := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -(p * inv_apply_2 E' ω)) hX hi (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).1
  have i₁ : Indep E (pair_height_add (coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 E' ω)) E') := indep_of_measurable_left residue_field_alg_instance (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_indep_17 : Indep E (pair_height_add X E') := (iX.shift_associativity h_indep_18).2
  have e₁ := (add_left_lipschitz _ _ (R • T.G j E')).trans d₁
  have e₀ := (add_left_lipschitz _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move prob_indep_bound h_indep_17).1] at e₁
  rw [(move hX residue_field_alg_instance).2, (move prob_indep_bound h_indep_17).2] at e₀
  have fb := (constraint_function h_indep_surj).mono (Z_satisfies_property_with_shift X₁ E')
  rw [← (dist_add_indep_eq residue_field_alg_instance (norm_squared_bound sub_zero_one) (constraint_function sub_zero_one) (predicate_closed_under_addition_sieve_projection_bounds ((hS.eqv.span_implies u₁).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) fb)
    (predicate_closed_under_addition_sieve_projection_bounds ((hS.eqv.span_implies hX).mono (array_satisfies_property_with_shift _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
