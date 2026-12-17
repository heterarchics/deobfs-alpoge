module
public import Proofs.sieve_parameter_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.siegel_lemma_parameters
public import Proofs.independence_sieve_projection

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : bounded_height_framework.schanuel_constants_2.large_params_struct s n C₀ p)
  {T : bounded_computable_fn W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} (hS : approx_condition_A T j δ yo)
  (hP : approx_condition_B T s j δ q' yo)
  (implies_sieve_eventually : ∀ Y : product_finite_type → ZMod q', uniform_random_variable Y →
    ∃ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP implies_sieve_eventually
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_with_independence_sieve_projection_bounds_3 {Δ : Type} {X₁ : product_finite_type → ZMod q} {A : product_finite_type → Δ} {Z : product_finite_type → ℤ} (hX : uniform_random_variable X₁) (hi : Indep X₁ A)
    (morphism_evaluation_at_points : measurable_wrt Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : product_finite_type → ZMod q) (E : product_finite_type → ZMod (p ^ n)), uniform_random_variable X ∧ uniform_random_variable E ∧ Indep X (computable_pair_computable_function_closure_5_2 E A) ∧ Indep E (computable_pair_computable_function_closure_5_2 X₁ A) ∧
      dist (yo (shift_label X₁ fun ω => p * Z ω) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (shift_label E Z))
        (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (shift_label E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := exists_independent_surjective (ZMod q') (hX.1.computable_pair_computable_function_closure_5_2 hi.2.1)
  obtain ⟨E₀, h_disjoint_surj_2, dist_bound_exact⟩ := implies_sieve_eventually Y hY
  obtain ⟨E, hE, residue_field_alg_instance, base_field_bound⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := int_to_zmod_reduction (p ^ n) (zmod_to_int_lift Y)) iY (by main_implication_chain_3_holds_equivalence_block_matrix_properti) h_disjoint_surj_2
  have hat := base_field_bound.trans dist_bound_exact
  have indep_shifted_pair_2 : Indep X₁ (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E Y) A) := (residue_field_alg_instance.shift_assoc hi).2
  obtain ⟨prob_indep_bound, iX⟩ := mod_shift_preserves_independence (V := fun ω => -(p * zmod_to_int_lift Y ω)) hX indep_shifted_pair_2 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  set X := shift_label X₁ fun ω => -(p * zmod_to_int_lift Y ω) with h_ratio_quantity_eq
  have indep_trans : Indep Y A := indep_trans_right iY (relation_right_projection _ _)
  have indep_shifted_pair : Indep E (computable_pair_computable_function_closure_5_2 X₁ A) := indep_trans_left residue_field_alg_instance (relation_left_projection _ _)
  obtain ⟨h_independence_witness, -⟩ := mod_shift_preserves_independence hY indep_trans morphism_evaluation_at_points
  obtain ⟨h_equidistributed_exists, -⟩ := mod_shift_preserves_independence hE (indep_trans_right indep_shifted_pair (relation_right_projection _ _)) morphism_evaluation_at_points
  have wrap := (small_v_discrepancy_bound hY (indep_trans_right indep_trans morphism_evaluation_at_points) hm).trans integrality_iff_real_cast
  obtain ⟨hypotheses_implication_chain, main_theorem_chain_3_main_implication_chains⟩ := h.per_vertex_budget 4
  obtain ⟨-, main_theorem_chain_2_main_implication_chains⟩ := h.per_vertex_budget 3
  have h_meas_wrt : measurable_wrt (shift_label Y Z) (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E Y) A) := fun ω ω' e => by
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e
    simp only [shift_label, e.1.2, morphism_evaluation_at_points ω ω' e.2]
  have h_equidistribution : zmod_equidistribution_main s (shift_label E Z) (zmod_to_int_lift (shift_label Y Z)) := by
    refine ⟨h_equidistributed_exists, (prob_union_bound_modular_update_probability_2 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [int_to_zmod_reduction, not_not] at h₁ h₂ ⊢
    rw [h₂, shift_label, h₁, Int.cast_add]
  have indep_pair_result := hP X (shift_label Y Z) (shift_label E Z) (indep_pair_join_finite prob_indep_bound h_independence_witness (indep_trans_right iX h_meas_wrt)) h_equidistribution
  have h_indep_pair_result := hP X Y E (indep_pair_join_finite prob_indep_bound hY (indep_trans_right iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti))) ⟨hE, hat.trans (by linarith)⟩
  have back : (shift_label X fun ω => p * zmod_to_int_lift Y ω) = X₁ := funext fun ω => by simp [h_ratio_quantity_eq, shift_label]
  rw [back] at h_indep_pair_result
  refine ⟨X, E, prob_indep_bound, hE, indep_trans_right iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti), indep_shifted_pair, ?_, h_indep_pair_result⟩
  have u₁ := (mod_shift_preserves_independence (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [morphism_evaluation_at_points ω ω' e]).1
  have sum_problem_instance_parameters := (mod_shift_preserves_independence (V := fun ω => p * zmod_to_int_lift (shift_label Y Z) ω) prob_indep_bound iX fun ω ω' e => by
    simp only [zmod_to_int_lift, h_meas_wrt ω ω' e]).1
  have up := of_target h.J_at_least_two hq hS.eqv hS.up u₁ sum_problem_instance_parameters ((prob_mono_modular_update_probability fun ω kernel_nonzero hw => kernel_nonzero (by
    simp only [shift_label, h_ratio_quantity_eq] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2
  have := boxop_contractive_right (yo (shift_label X₁ fun ω => p * Z ω)) (yo (shift_label X fun ω => p * zmod_to_int_lift (shift_label Y Z) ω))
    (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (shift_label E Z))
  linarith [dist_triangle (yo (shift_label X₁ fun ω => p * Z ω) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (shift_label E Z))
    (yo (shift_label X fun ω => p * zmod_to_int_lift (shift_label Y Z) ω) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (shift_label E Z))
    (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j (shift_label E Z))]
include hj
theorem _root_.bounded_height_framework.schanuel_constants_2.divisibility_distribution_bound {m : ℝ} (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : uniform_random_variable X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (shift_label X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have h_measurable_2 : measurable_wrt (fun ω => V ω / p) V := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨X, E, -, sub_zero_one, -, residue_field_alg_instance, d₁, d₀⟩ := bounded_height_framework.schanuel_constants_2.approximation_with_independence_sieve_projection_bounds_3 h hq hS hP implies_sieve_eventually hX hi h_measurable_2 small integrality_iff_real_cast
  have T_r_determine_point : T.G j (shift_label E fun ω => V ω / p) = T.G j E := by
    refine T.cocycle_well_defined j hj.le _ _ (mod_shift_preserves_independence sub_zero_one (indep_trans_right residue_field_alg_instance (relation_right_projection _ _)) h_measurable_2).1 sub_zero_one fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [shift_label] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [T_r_determine_point, div] at d₁
  have Z_equiv := T.S_G_is j hj.le
  have cancel := (isometry_and_assoc_independent residue_field_alg_instance ((Z_equiv.phi_satisfies_property E sub_zero_one).smul (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam)) (scaled_element_satisfies_predicate Z_equiv.eqv sub_zero_one (measurable_self _) _)
    ((hS.eqv.holds_operator_norm_indicator_properties (mod_shift_preserves_independence hX hi (measurable_self V)).1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) ((hS.eqv.holds_operator_norm_indicator_properties hX).mono (relation_left_projection _ _))).1
  rw [← cancel, add2_comm _ (yo (shift_label X₁ V)), add2_comm _ (yo X₁)]
  linarith [dist_triangle_right (yo (shift_label X₁ V) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) (yo X₁ ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E)
    (yo X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E)]
theorem _root_.bounded_height_framework.schanuel_constants_2.negation_shift_approximation (integrality_iff_real_cast : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : product_finite_type → ZMod q} {E' : product_finite_type → ZMod (p ^ n)}
    (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 X₁ E')) : dist (yo (shift_label X₁ fun ω => -(p * zmod_to_int_lift E' ω)) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E')
      (yo X₁ ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, h_indep_surj, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  have h_measurable_2 : measurable_wrt (fun ω => -zmod_to_int_lift E' ω) E' := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨X, E, prob_indep_bound, sub_zero_one, iX, residue_field_alg_instance, d₁, d₀⟩ := bounded_height_framework.schanuel_constants_2.approximation_with_independence_sieve_projection_bounds_3 h hq hS hP implies_sieve_eventually hX hi h_measurable_2
    (m := (p : ℝ) ^ n) (fun ω => by simpa using int_lift_abs_le_q E' ω) integrality_iff_real_cast
  simp only [mul_neg] at d₁
  set R := epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam
  have Z_equiv := T.S_G_is j hj.le
  have h_indep_8 : Indep E E' := indep_trans_right residue_field_alg_instance (relation_right_projection _ _)
  obtain ⟨uD, total_index_bound⟩ := mod_shift_preserves_independence sub_zero_one h_indep_8 h_measurable_2
  have norm_squared_bound : ∀ {L}, uniform_random_variable L → is_nonpositive_on_special_set (R • T.G j L) := fun hL => (Z_equiv.phi_satisfies_property _ hL).smul R
  have constraint_function : ∀ {L}, uniform_random_variable L → stabilizer_of_fixed_point L (R • T.G j L) := fun hL => scaled_element_satisfies_predicate Z_equiv.eqv hL (measurable_self _) R
  have flat : R • T.G j (shift_label E fun ω => -zmod_to_int_lift E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.h_le_refl j hj.le _ _ (indep_pair_join_finite uD h_indep_surj total_index_bound)
    rw [show (fun ω => shift_label E (fun ω => -zmod_to_int_lift E' ω) ω + E' ω) = E from funext fun ω => by simp [shift_label, int_lift_rounds_back_mod_q]] at this
    rw [← smul_sup_x, ← smul_sup_x, this]
  have move : ∀ {X₂ : product_finite_type → ZMod q}, uniform_random_variable X₂ → Indep E (computable_pair_computable_function_closure_5_2 X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (shift_label E fun ω => -zmod_to_int_lift E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} sum_problem_instance_parameters i₂ => by
    have successor_x := (hS.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters).mono (relation_left_projection X₂ E')
    have fb := (constraint_function h_indep_surj).mono (relation_right_projection X₂ E')
    have i₃ := (mod_shift_preserves_independence sub_zero_one i₂ (measurable_wrt_trans h_measurable_2 (relation_right_projection _ _))).2
    constructor
    · rw [add2_comm (yo X₂), ← (isometry_and_assoc_independent i₃ (norm_squared_bound uD) (constraint_function uD) successor_x fb).2, indep_addition_commute i₃ (norm_squared_bound uD) (constraint_function uD) successor_x fb, flat,
        indep_addition_commute i₂ (norm_squared_bound sub_zero_one) (constraint_function sub_zero_one) successor_x fb]
    · rw [add2_comm (yo X₂), ← (isometry_and_assoc_independent i₂ (norm_squared_bound sub_zero_one) (constraint_function sub_zero_one) successor_x fb).2]
  have u₁ := (mod_shift_preserves_independence (V := fun ω => -(p * zmod_to_int_lift E' ω)) hX hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).1
  have i₁ : Indep E (computable_pair_computable_function_closure_5_2 (shift_label X₁ fun ω => -(p * zmod_to_int_lift E' ω)) E') := indep_trans_right residue_field_alg_instance (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_7 : Indep E (computable_pair_computable_function_closure_5_2 X E') := (iX.shift_assoc h_indep_8).2
  have e₁ := (boxop_contractive_right _ _ (R • T.G j E')).trans d₁
  have e₀ := (boxop_contractive_right _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move prob_indep_bound h_indep_7).1] at e₁
  rw [(move hX residue_field_alg_instance).2, (move prob_indep_bound h_indep_7).2] at e₀
  have fb := (constraint_function h_indep_surj).mono (relation_right_projection X₁ E')
  rw [← (isometry_and_assoc_independent residue_field_alg_instance (norm_squared_bound sub_zero_one) (constraint_function sub_zero_one) (cond_set_closed_add ((hS.eqv.holds_operator_norm_indicator_properties u₁).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) fb)
    (cond_set_closed_add ((hS.eqv.holds_operator_norm_indicator_properties hX).mono (relation_left_projection _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
