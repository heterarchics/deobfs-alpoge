module
public import Proofs.equivariant_approximation_error
public import Proofs.schanuel_growth_parameters
public import Proofs.covering_bound_approximation
public import Proofs.proximity_distance_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space sieve_projection_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section admissible_sequence_structure
variable {lam η τ κ ℓ δ π : ℝ} {T : flat_sequence W n lam η} (ok : base_change_data (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (saturation_set → ZMod (p ^ n)) → W.M.F} (mid : approx_condition_D T j δ yh) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
  {Y_sum_component : W.M.F} (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π)
include mid hE
include ok hp hj unique_derivation_implies_homogeneous_irreducibility hπ
end admissible_sequence_structure
variable {s : Sc} {T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {κ ℓ δ : ℝ} (ok : base_change_data (p ^ n) s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : lifting_structure_weighted_triple_approximation s (p ^ n) q q')
  {yh : (saturation_set → ZMod (p ^ n)) → W.M.F} (mid : approx_condition_D T j δ yh)
include ok hj mid
omit hp in
theorem _root_.bounded_height_framework.schanuel_constants_2.distance_bound_for_zmod_combinations {E₁ E₂ E₁' E₂' : saturation_set → ZMod (p ^ n)} {V₁ V₂ : saturation_set → ℤ} (h₁ : zmod_equidistribution_main s E₁ V₁) (h₂ : zmod_equidistribution_main s E₂ V₂)
    (h₁' : zmod_equidistribution_main s E₁' V₁) (h₂' : zmod_equidistribution_main s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lam_eq • T.G j E₂) (yh E₁' ⊞₂ s.lam_eq • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.mutual_info_fano_fintype.Z_satisfies_relation mid.eqv mid.up h₁.1 h₁'.1 (two_approximations_agree_mostly h₁ h₁')
  rw [ok.lam_toNNReal_coe_eq] at this
  linarith [shift_preserves_distance_orthogonal_shift_algebra (yh E₁) (s.lam_eq • T.G j E₂) (yh E₁') (s.lam_eq • T.G j E₂'), bounded_height_framework.schanuel_constants_2.dist_scaled_g_bound (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem _root_.bounded_height_framework.schanuel_constants_2.exists_close_point_for_pair_of_subsets {E₁ E₂ : saturation_set → ZMod (p ^ n)} (h₁ : zmod_equidistribution_main s E₁ (inv_apply_2 B.X)) (h₂ : zmod_equidistribution_main s E₂ (inv_apply_2 B.Y)) :
    ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧ ∀ E₁' E₂', zmod_equidistribution_main s E₁' (inv_apply_2 B.X) → zmod_equidistribution_main s E₂' (inv_apply_2 B.Y) →
      dist z (yh E₁' ⊞₂ s.lam_eq • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have h_equiv_pair := (B.equiv_extension_preserves_injectivity sz.two sz.exists_equiv_pair_condition).1
  refine ⟨preserves_truncation (pair_height_add B.X B.Y) (yh E₁ ⊞₂ s.lam_eq • T.G j E₂), holds_for_shifted _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have Z_satisfies_relation := fixed_point_projection_bound_probabilistic_independence_bounds (pair_height_add B.X B.Y) (yh E₁ ⊞₂ s.lam_eq • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [smul_add_distributive, mid.eqv g _ h₁.1, smul_comm g, (T.G_satisfies_property j hj.le).eqv g _ h₂.1]
    exact bounded_height_framework.schanuel_constants_2.distance_bound_for_zmod_combinations ok hj mid (group_action_preserves_lift h₁ h_equiv_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properties) hg) (group_action_preserves_lift h₂ h_equiv_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properties) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add Z_satisfies_relation (bounded_height_framework.schanuel_constants_2.distance_bound_for_zmod_combinations ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem _root_.bounded_height_framework.schanuel_constants_2.exists_close_point_with_error_bound : ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧
    (∀ E₁ E₂, zmod_equidistribution_main s E₁ (inv_apply_2 B.X) → zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) →
      dist z (yh E₁ ⊞₂ s.lam_eq • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → p_adic_norm_formula (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z)) ≤ π →
      p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Box_g6_eval) →
        dist (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.equiv_extension_preserves_injectivity sz.two sz.exists_equiv_pair_condition
  obtain ⟨h_indep_pair_11, h_indep_8, iterate_six_unfold⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B 6)
  have sh := sz.share
  have bounded_dimension_reduction_holds := sz.inverse_j_fifth_nonneg
  obtain ⟨h_submod_setup, unitary_approx_data, h_approx_setup⟩ := sz.nilpotent_vector_in_span _ h_indep_pair_11
  obtain ⟨true_side_finset, us, is, embed_to_r_vector⟩ := exists_uniform_disagreeing (V := real_span_lie _ (inv_apply_2 (def_height_bounds_and_constructions_4 B 6))) iterate_six_unfold (fun _ _ e => by rw [real_span_lie, real_span_lie, inv_apply_2, inv_apply_2, e]) unitary_approx_data
  obtain ⟨E₀, u₀, p₀⟩ := sz.invariant_submodule_complement _ h_indep_8
  obtain ⟨E₂, sum_problem_instance_parameters, i₂, p₂⟩ := exists_uniform_disagreeing (V := real_span_lie _ (inv_apply_2 B.Y)) is.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) u₀
  replace embed_to_r_vector := embed_to_r_vector.trans h_approx_setup
  replace p₂ := p₂.trans p₀
  have indep_shifted_pair_9 : Indep E₂ (pair_height_add true_side_finset (def_height_bounds_and_constructions_4 B 6)) := indep_of_measurable_right i₂ (array_satisfies_property_with_shift _ _)
  set E₁ := height_inv_real_le_two true_side_finset E₂ (-6)
  have hE : proper_analytic_action_data (pair_height_add E₁ E₂) := uniformity_scaled_pair (lin_indep_pair_nonzero us sum_problem_instance_parameters (indep_of_measurable_left indep_shifted_pair_9 (array_satisfies_property_with_shift _ _)).symm) _
  have scaled_matrix_entry_expansion : height_inv_real_le_two E₁ E₂ 6 = true_side_finset := funext fun ω => by simp [E₁, height_inv_real_le_two]
  have p₁ := sz.degree_six_exceptional_bound B embed_to_r_vector p₂
  have h_equidistribution_2 : zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) := ⟨sum_problem_instance_parameters, by linarith⟩
  have zmod_equidist_all : ∀ v : Fin 3, zmod_equidistribution_main s (height_inv_real_le_two E₁ E₂ (degree_triple v)) (inv_apply_2 (def_height_bounds_and_constructions_4 B (degree_triple v))) := fun v =>
    ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE _)).1, by linarith [sz.combined_exceptional_bound B p₁ p₂ (fin_three_bounded_by_six v)]⟩
  obtain ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation⟩ := bounded_height_framework.schanuel_constants_2.exists_close_point_for_pair_of_subsets ok hj B sz mid ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1, by linarith⟩ h_equidistribution_2
  refine ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z
  have triple_y_one_one_y_inv : stabilizer_of_coloring (pair_height_add B.X B.Y) u := scaled_family_satisfies_condition hp uXY.1 (fun v => group_action_stabilizer_invariance B frobenius_lift_degree_bound_result _) _
  set Y_sum_component := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) fun v => yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ s.lam_eq • T.G j E₂ with unique_derivation_implies_homogeneous_irreducibility
  have successor_x : ∀ v : Fin 3, stabilizer_of_coloring (pair_height_add E₁ E₂) (yh (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ s.lam_eq • T.G j E₂) := fun v =>
    predicate_closed_under_addition_sieve_projection_bounds (swap_preserves_relation_weighted_triple_approximation mid hE _) (measurable_smul_closed (((T.G_satisfies_property j hj.le).eqv.span_implies sum_problem_instance_parameters).mono (Z_satisfies_property_with_shift _ _)) _)
  have close : dist Y_sum_component u ≤ 3 * e := by
    refine (scaled_family_lipschitz_bound hp hE.1 uXY.1 successor_x (fun v => group_action_stabilizer_invariance B frobenius_lift_degree_bound_result _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (Z_satisfies_relation _ _ (sz.group_action_preserves_approximation_x B (zmod_equidist_all v)) (sz.group_action_preserves_approximation_y B h_equidistribution_2 (degree_triple v))).trans he
    rwa [← _root_.dist_smul (B.g (degree_triple v)), smul_add_distributive, smul_comm (B.g _), mid.eqv _ _ ((zmod_equidist_all v).1.loc_action _),
      (T.G_satisfies_property j hj.le).eqv _ _ (sum_problem_instance_parameters.loc_action _), stabilizer_double_action_identity, stabilizer_double_action_identity, dist_comm] at this
  have close' : dist (preserves_truncation true_side_finset Y_sum_component) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) u) ≤ 3 * e := by
    rw [← projection_coincidence_under_independence indep_shifted_pair_9 (array_satisfies_property_with_shift _ _) ((scaled_family_satisfies_condition hp hE.1 successor_x _).mono
        (indep_pair_transitivity (scaled_difference_preserves_property (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _) _) (array_satisfies_property_with_shift _ _))),
      ← projection_coincidence_under_independence is.symm (Z_satisfies_property_with_shift _ _) (triple_y_one_one_y_inv.mono (combined_family_relation B 6))]
    exact (conditional_expectation_is_contraction _ _ _).trans close
  have h_norm_le_add := (norm_triangle_inequality_via_projection _ _).trans (add_le_add hπ close)
  have low := lower_bound_for_combined_parameter ok hp hj mid hE unique_derivation_implies_homogeneous_irreducibility h_norm_le_add (by positivity)
  have high := upper_bound_for_combined_parameter ok hp hj mid hE unique_derivation_implies_homogeneous_irreducibility h_norm_le_add
  rw [scaled_matrix_entry_expansion] at low high
  have score_function : 0 ≤ 2 * s.lam * κ := by have := ok.log_sum_nonneg; have := ok.kappa_is_nonnegative; positivity
  have main := distance_bound_via_parameters (T.h_eqv_measurable j hj) (T.Q_leq_hom_subgroup j hj) us (holds_for_shifted true_side_finset Y_sum_component) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right score_function))
    ((add_le_add_left ((norm_triangle_inequality_via_projection _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.cocycle_norm_bound j hj _ us).trans hQ)
  have last := (ok.mutual_info_fano_fintype.le_distance_bound_with_threshold (T.h_eqv_measurable j hj).eqv (T.Q_leq_hom_subgroup j hj) us hat.1
    (two_approximations_agree_mostly ⟨us, embed_to_r_vector.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.upper_bound_epsilon_bound_formulas_2 ok.kappa_is_nonnegative)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (preserves_truncation true_side_finset Y_sum_component) _ ▸ close') main last)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
