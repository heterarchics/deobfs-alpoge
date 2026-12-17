module
public import Proofs.counting_bound_approximation
public import Proofs.schanuel_growth_parameters
public import Proofs.covering_bound_approximation
public import Proofs.smoothed_distance_bound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space sieve_projection_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section admissible_sequence_structure
variable {lam η τ κ ℓ δ π : ℝ} {T : bounded_computable_fn W n lam η} (ok : valid_encoding_structure_conditional_midpoint_protocol (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (product_finite_type → ZMod (p ^ n)) → W.M.F} (mid : approx_condition_D T j δ yh) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
  {Y_sum_component : W.M.F} (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => yh (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : norm_from_origin (proj_onto_special_set Y_sum_component) ≤ π)
include mid hE
include ok hp hj unique_derivation_implies_homogeneous_irreducibility hπ
end admissible_sequence_structure
variable {s : Sc} {T : bounded_computable_fn W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {κ ℓ δ : ℝ} (ok : valid_encoding_structure_conditional_midpoint_protocol (p ^ n) s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : approximation_condition_weighted_triple_approximation s (p ^ n) q q')
  {yh : (product_finite_type → ZMod (p ^ n)) → W.M.F} (mid : approx_condition_D T j δ yh)
include ok hj mid
omit hp in
theorem _root_.bounded_height_framework.schanuel_constants_2.dist_bound_shifted_sum {E₁ E₂ E₁' E₂' : product_finite_type → ZMod (p ^ n)} {V₁ V₂ : product_finite_type → ℤ} (h₁ : zmod_equidistribution_main s E₁ V₁) (h₂ : zmod_equidistribution_main s E₂ V₂)
    (h₁' : zmod_equidistribution_main s E₁' V₁) (h₂' : zmod_equidistribution_main s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.s_eq_lam • T.G j E₂) (yh E₁' ⊞₂ s.s_eq_lam • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.mutual_info_fano_bound_fintype.of_target mid.eqv mid.up h₁.1 h₁'.1 (good_functions_agree_mostly h₁ h₁')
  rw [ok.lam_to_nnreal_coe_id] at this
  linarith [shift_isometry (yh E₁) (s.s_eq_lam • T.G j E₂) (yh E₁') (s.s_eq_lam • T.G j E₂'), bounded_height_framework.schanuel_constants_2.dist_bound_same_V (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem _root_.bounded_height_framework.schanuel_constants_2.exists_close_point {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (h₁ : zmod_equidistribution_main s E₁ (zmod_to_int_lift B.X)) (h₂ : zmod_equidistribution_main s E₂ (zmod_to_int_lift B.Y)) :
    ∃ z : W.M.F, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) z ∧ ∀ E₁' E₂', zmod_equidistribution_main s E₁' (zmod_to_int_lift B.X) → zmod_equidistribution_main s E₂' (zmod_to_int_lift B.Y) →
      dist z (yh E₁' ⊞₂ s.s_eq_lam • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have h_equiv_pair := (B.pair_AD_satisfies sz.two sz.exists_equiv_pair_condition).1
  refine ⟨proj_onto_config_range (computable_pair_computable_function_closure_5_2 B.X B.Y) (yh E₁ ⊞₂ s.s_eq_lam • T.G j E₂), projection_is_fixed_point _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have of_target := dist_bound_via_group_action (computable_pair_computable_function_closure_5_2 B.X B.Y) (yh E₁ ⊞₂ s.s_eq_lam • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [smul_add_2, mid.eqv g _ h₁.1, smul_comm g, (T.S_G_is j hj.le).eqv g _ h₂.1]
    exact bounded_height_framework.schanuel_constants_2.dist_bound_shifted_sum ok hj mid (group_action_preserves_good_under_local h₁ h_equiv_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properti) hg) (group_action_preserves_good_under_local h₂ h_equiv_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properti) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add of_target (bounded_height_framework.schanuel_constants_2.dist_bound_shifted_sum ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem _root_.bounded_height_framework.schanuel_constants_2.exists_center_with_decoding_bound : ∃ z : W.M.F, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) z ∧
    (∀ E₁ E₂, zmod_equidistribution_main s E₁ (zmod_to_int_lift B.X) → zmod_equidistribution_main s E₂ (zmod_to_int_lift B.Y) →
      dist z (yh E₁ ⊞₂ s.s_eq_lam • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → norm_from_origin (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z)) ≤ π →
      norm_from_origin (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Box_g6_eval) →
        dist (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.pair_AD_satisfies sz.two sz.exists_equiv_pair_condition
  obtain ⟨h_indep_pair_4, h_indep, choice_divides_power_of_two⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (sz.commutator_satisfies B 6)
  have sh := sz.share
  have bounded_dimension_reduction_holds := sz.inverse_power_nonneg
  obtain ⟨h_submod_setup, unitary_approx_data, h_approx_setup⟩ := sz.implies_sieve_eventually _ h_indep_pair_4
  obtain ⟨true_side_finset, us, is, substitution_hom⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := int_to_zmod_reduction _ (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B 6))) choice_divides_power_of_two (fun _ _ e => by rw [int_to_zmod_reduction, int_to_zmod_reduction, zmod_to_int_lift, zmod_to_int_lift, e]) unitary_approx_data
  obtain ⟨E₀, u₀, p₀⟩ := sz.invariant_submodule_complement _ h_indep
  obtain ⟨E₂, sum_problem_instance_parameters, i₂, p₂⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := int_to_zmod_reduction _ (zmod_to_int_lift B.Y)) is.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properti) u₀
  replace substitution_hom := substitution_hom.trans h_approx_setup
  replace p₂ := p₂.trans p₀
  have indep_shifted_pair_3 : Indep E₂ (computable_pair_computable_function_closure_5_2 true_side_finset (linear_combination_def_weighted_triple_approximation B 6)) := indep_trans_left i₂ (relation_left_projection _ _)
  set E₁ := span_scaled_element true_side_finset E₂ (-6)
  have hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) := combined_seq_pair_property (indep_pair_join_finite us sum_problem_instance_parameters (indep_trans_right indep_shifted_pair_3 (relation_left_projection _ _)).symm) _
  have base_case_implies_step : span_scaled_element E₁ E₂ 6 = true_side_finset := funext fun ω => by simp [E₁, span_scaled_element]
  have p₁ := sz.mismatch_bound_for_composed_eval B substitution_hom p₂
  have h_equidistribution_2 : zmod_equidistribution_main s E₂ (zmod_to_int_lift B.Y) := ⟨sum_problem_instance_parameters, by linarith⟩
  have zmod_equidist_all : ∀ v : Fin 3, zmod_equidistribution_main s (span_scaled_element E₁ E₂ (degree_triple v)) (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B (degree_triple v))) := fun v =>
    ⟨(indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1, by linarith [sz.combined_approximation_bound_weighted_triple_approximation B p₁ p₂ (index_v_le_six v)]⟩
  obtain ⟨z, cubic_polynomial_log_height_main_inequality, of_target⟩ := bounded_height_framework.schanuel_constants_2.exists_close_point ok hj B sz mid ⟨(indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1, by linarith⟩ h_equidistribution_2
  refine ⟨z, cubic_polynomial_log_height_main_inequality, of_target, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z
  have triple_y_one_one_y_inv : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) u := weighted_triple_preserves_membership hp uXY.1 (fun v => action_preserves_fixed_point B cubic_polynomial_log_height_main_inequality _) _
  set Y_sum_component := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) fun v => yh (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ s.s_eq_lam • T.G j E₂ with unique_derivation_implies_homogeneous_irreducibility
  have successor_x : ∀ v : Fin 3, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E₁ E₂) (yh (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ s.s_eq_lam • T.G j E₂) := fun v =>
    cond_set_closed_add (membership_of_mapped_element mid hE _) (cond_set_closed_smul (((T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters).mono (relation_right_projection _ _)) _)
  have close : dist Y_sum_component u ≤ 3 * e := by
    refine (weighted_triple_lipschitz hp hE.1 uXY.1 successor_x (fun v => action_preserves_fixed_point B cubic_polynomial_log_height_main_inequality _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (of_target _ _ (sz.group_action_preserves_good_at_point B (zmod_equidist_all v)) (sz.group_action_preserves_good_at_bY B h_equidistribution_2 (degree_triple v))).trans he
    rwa [← _root_.dist_smul (B.g (degree_triple v)), smul_add_2, smul_comm (B.g _), mid.eqv _ _ ((zmod_equidist_all v).1.loc_rename _),
      (T.S_G_is j hj.le).eqv _ _ (sum_problem_instance_parameters.loc_rename _), group_action_double_inverse, group_action_double_inverse, dist_comm] at this
  have close' : dist (proj_onto_config_range true_side_finset Y_sum_component) (proj_onto_config_range (linear_combination_def_weighted_triple_approximation B 6) u) ≤ 3 * e := by
    rw [← proj_eq_when_indep indep_shifted_pair_3 (relation_left_projection _ _) ((weighted_triple_preserves_membership hp hE.1 successor_x _).mono
        (indep_pair_projection (shift_preserves_condition_weighted_triple_approximation (relation_right_projection _ _) (relation_left_projection _ _) _) (relation_left_projection _ _))),
      ← proj_eq_when_indep is.symm (relation_right_projection _ _) (triple_y_one_one_y_inv.mono (commutator_property B 6))]
    exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans close
  have h_norm_le_add := (norm_of_map_bounded _ _).trans (add_le_add hπ close)
  have low := main_bound_with_identity ok hp hj mid hE unique_derivation_implies_homogeneous_irreducibility h_norm_le_add (by positivity)
  have high := auxiliary_bound_simplified ok hp hj mid hE unique_derivation_implies_homogeneous_irreducibility h_norm_le_add
  rw [base_case_implies_step] at low high
  have threshold_power : 0 ≤ 2 * s.lam * κ := by have := ok.log_sum_nonneg; have := ok.kappa_nonneg_epsilon_bound_formulas; positivity
  have main := dist_bound_via_lower_upper (T.h_eqv_measurable j hj) (T.q_satisfies_indexed_norm_entropy_fiber_3 j hj) us (projection_is_fixed_point true_side_finset Y_sum_component) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right threshold_power))
    ((add_le_add_left ((norm_of_map_bounded _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.cocycle_norm_bound j hj _ us).trans hQ)
  have last := (ok.mutual_info_fano_bound_fintype.dist_bound_exact (T.h_eqv_measurable j hj).eqv (T.q_satisfies_indexed_norm_entropy_fiber_3 j hj) us hat.1
    (good_functions_agree_mostly ⟨us, substitution_hom.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.le_one_plus_eta_times_lo ok.kappa_nonneg_epsilon_bound_formulas)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (proj_onto_config_range true_side_finset Y_sum_component) _ ▸ close') main last)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
