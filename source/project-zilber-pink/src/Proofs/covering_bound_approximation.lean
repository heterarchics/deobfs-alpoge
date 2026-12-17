module
public import Proofs.weighted_triple_approximation_2
public import Proofs.schanuel_growth_parameters
public import Proofs.eventually_prime_bounds
public import Proofs.equivariant_approximation_error

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space sieve_projection_bounds weighted_triple_approximation
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type} {n : ℕ}
namespace weighted_triple_approximation
variable [W.IsDense]
variable {s : Sc} {T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)} {κ ℓ : ℝ} (ok : base_change_data (p ^ n) s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : lifting_structure_weighted_triple_approximation s (p ^ n) q q')
include ok hj
omit hp in
theorem _root_.bounded_height_framework.schanuel_constants_2.dist_scaled_g_bound {E E' : saturation_set → ZMod (p ^ n)} {V : saturation_set → ℤ} (h : zmod_equidistribution_main s E V) (h' : zmod_equidistribution_main s E' V) :
    dist (s.lam_eq • T.G j E) (s.lam_eq • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.lam_eq, ok.lam_toNNReal_coe_eq] using ok.mutual_info_fano_fintype.le_distance_bound_with_threshold (equivariant_smul_preserves_equivariance (T.G_satisfies_property j hj.le).eqv s.lam_eq)
    ((T.G_monotone_in_A j hj.le).smul s.lam_eq) h.1 h'.1 (two_approximations_agree_mostly h h')
include hp sz
section admissible_sequence_structure
variable {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) (hi : Indep B.X (pair_height_add E B.Y)) {Y_sum_component : W.M.F}
  (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) fun v => s.lam_eq • gamma_condition W (def_height_bounds_and_constructions_4 B (degree_triple v)) ⊞₂ s.lam_eq • T.G j E)
include hE hi unique_derivation_implies_homogeneous_irreducibility
theorem _root_.bounded_height_framework.schanuel_constants_2.covering_bound (h_winding_integral : probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π) :
    approx_shift_invariance (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (def_height_bounds_and_constructions_4 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) Y_sum_component) := by
  have h_linear_comb_preserves := indexed_family_preserves_relation B (array_satisfies_property_with_shift B.X (pair_height_add E B.Y)) (measurable_transitivity (Z_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _))
  have measurable_shifted_pair_3 : measurable_wrt E (pair_height_add B.X (pair_height_add E B.Y)) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have measurable_reduction : measurable_wrt (real_span_lie (p ^ n) (inv_apply_2 B.X)) (pair_height_add B.X (pair_height_add E B.Y)) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have small : ∀ v : ℕ, v ≤ 6 →
      probability_x (fun ω => height_inv_real_le_two (real_span_lie _ (inv_apply_2 B.X)) E v ω ≠ ((def_height_bounds_and_constructions_4 B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v boolean_component_weight => by
    have := sz.combined_exceptional_bound B (prob_of_false (A := fun ω => real_span_lie (p ^ n) (inv_apply_2 B.X) ω ≠ _) fun _ h => h rfl).le h_winding_integral boolean_component_weight
    simp only [real_span_lie, inv_apply_2, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.inverse_j_fifth_nonneg]
  have h_small_six := small 6 le_rfl
  rw [Nat.cast_ofNat] at h_small_six
  refine main_counting_estimate_with_move ok hp hj (.inl rfl) (hi.1.pair_height_add hi.2.1) hE measurable_shifted_pair_3 measurable_reduction (c := fun v => s.lam_eq • gamma_condition W (def_height_bounds_and_constructions_4 B (degree_triple v)))
    (fun v => measurable_smul_closed ((W_Z_satisfies_predicate (hi.1.loc_action _)).mono (h_linear_comb_preserves _)) _) (fun v L hL iL => ?_) unique_derivation_implies_homogeneous_irreducibility hπ (h_linear_comb_preserves 6) h_small_six
  have hf := equivariant_smul_preserves_equivariance (T.transform_G_has_property j hj).eqv s.lam_eq
  have le := (T.f_eval_valuation_le_one j hj).smul s.lam_eq
  have sc_inv_lam_pow_c := le_implies_shift_invariance hf le hL (indep_of_measurable_left iL (h_linear_comb_preserves (degree_triple v))) fun x => (x.val : ZMod (p ^ n))
  have score_function := ok.mutual_info_fano_fintype.le_distance_bound_with_threshold hf le (shift hL iL (scaled_difference_preserves_property measurable_reduction measurable_shifted_pair_3 (degree_triple v))).1
    (shift (f := fun ω => ((def_height_bounds_and_constructions_4 B (degree_triple v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [h_linear_comb_preserves _ _ _ e]).1
    ((density_monotone_equidistribution_zeta_properties_3 fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (fin_three_bounded_by_six v)))
  rw [show (s.lam_eq : ℝ) = s.lam from ok.lam_toNNReal_coe_eq] at score_function
  exact le_trans (sc_inv_lam_pow_c ▸ add_right_lipschitz_sieve_projection_bounds _ _ _) score_function
theorem _root_.bounded_height_framework.schanuel_constants_2.zero_condition : approx_pair_shift_probabilistic_independence_bounds_2 0 (transport_y_along_coloring (def_height_bounds_and_constructions_4 B 6) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) Y_sum_component)) fun X => epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • gamma_condition W X := by
  have h_linear_comb_preserves := indexed_family_preserves_relation B (array_satisfies_property_with_shift B.X (pair_height_add E B.Y)) (measurable_transitivity (Z_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _))
  have prob_indep_bound : ∀ v, proper_analytic_action_data (def_height_bounds_and_constructions_4 B v) := fun v => (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B v)).1
  have main_upper_bound_expression : ∀ v, stabilizer_of_coloring (pair_height_add B.X (pair_height_add E B.Y)) (s.lam_eq • gamma_condition W (def_height_bounds_and_constructions_4 B v)) := fun v =>
    measurable_smul_closed ((W_Z_satisfies_predicate (prob_indep_bound v).1).mono (h_linear_comb_preserves v)) _
  have constraint_function : stabilizer_of_coloring (pair_height_add B.X (pair_height_add E B.Y)) (s.lam_eq • T.G j E) :=
    measurable_smul_closed (((T.G_satisfies_property j hj.le).eqv.span_implies hE).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) _
  obtain ⟨X₀, h₀, i₀⟩ := integer_module_rank_bound (ZMod q) (hi.1.pair_height_add hi.2.1)
  obtain ⟨g, variable_inl, shift_preserves_span_pair⟩ := exists_shift_fixing_independent (f := X₀) (indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity sz.two sz.exists_equiv_pair_condition)).1 (i₀.shift_associativity hi).2
    (array_satisfies_property_with_shift _ _)
  have g₀ : loc_action g X₀ = X₀ := stabilizer_preserves_compatible shift_preserves_span_pair (array_satisfies_property_with_shift _ _)
  have mem_pow_mul_E : loc_action g E = E := stabilizer_preserves_compatible shift_preserves_span_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have e2_product_positive := shifted_poly_additive_correction B variable_inl (stabilizer_preserves_compatible shift_preserves_span_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properties))
  have h_proper_analytic_9 : ∀ v, proper_analytic_action_data (pair_height_add (def_height_bounds_and_constructions_4 B v) X₀) := fun v => lin_indep_pair_nonzero (prob_indep_bound v) h₀ (indep_of_measurable_left i₀ (h_linear_comb_preserves v)).symm
  have keep := group_action_invariance_weighted_triple_approximation hp ok.epsilon_bound_sum_equals_three_lambda h₀ i₀ (h_linear_comb_preserves 6) (fun v => predicate_closed_under_addition_sieve_projection_bounds (main_upper_bound_expression (degree_triple v)) constraint_function) g₀ (e2_product_positive 6) fun v => by
    rw [(dist_add_indep_eq i₀ ((loc_implies_of_construction h₀.1).smul _) (measurable_smul_closed (W_Z_satisfies_predicate h₀.1) _) (main_upper_bound_expression _) constraint_function).2, smul_add_distributive, Sc.lam_eq, ← box_equivariant,
      smul_comm g, smul_comm g, smul_add_distributive, W_equivariance g h₀.1, W_equivariance g (prob_indep_bound _).1, (T.G_satisfies_property j hj.le).eqv g _ hE, g₀, mem_pow_mul_E, e2_product_positive,
      op_commutativity (gamma_condition W X₀), le_constant_map _ _ (h_proper_analytic_9 _), op_commutativity (gamma_condition W X₀)]
  obtain ⟨eqv, base⟩ := section_action_is_equiv_and_identity (prob_indep_bound 6) (holds_for_shifted (def_height_bounds_and_constructions_4 B 6) Y_sum_component)
  refine equiv_dist_bound_under_addition eqv (equivariant_smul_preserves_equivariance W_is_equiv _) (h_proper_analytic_9 6) ?_
  rw [← e2_product_positive, section_action_gives_group_action (holds_for_shifted _ Y_sum_component), base, unique_derivation_implies_homogeneous_irreducibility, keep, dist_self]
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_error_bound_weighted_triple_approximation (h_winding_integral : probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π) :
    approx_condition_A T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (transport_y_along_coloring (def_height_bounds_and_constructions_4 B 6) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) Y_sum_component)) := by
  have prob_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B 6)).1
  refine ⟨(section_action_is_equiv_and_identity prob_indep_bound (holds_for_shifted _ Y_sum_component)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (bounded_height_framework.schanuel_constants_2.zero_condition ok hp hj B sz hE hi unique_derivation_implies_homogeneous_irreducibility X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := equiv_basis_exists prob_indep_bound hX'
    rw [section_action_gives_group_action (holds_for_shifted _ Y_sum_component)]
    exact (equiv_invariance_under_group_action (T.h_eqv_measurable j hj).eqv (bounded_height_framework.schanuel_constants_2.covering_bound ok hp hj B sz hE hi unique_derivation_implies_homogeneous_irreducibility h_winding_integral hπ) g L hL iL).trans_eq (by ring)
  · have := ok.log_sum_nonneg
    have := ok.kappa_is_nonnegative
    positivity
end admissible_sequence_structure
theorem _root_.bounded_height_framework.schanuel_constants_2.existence_approximation_with_error : ∃ z : W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) z ∧
    (∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist z (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, p_adic_norm_formula (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z)) ≤ π →
      approx_condition_A T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (transport_y_along_coloring B.Box_g6_eval (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z))) := by
  have uXY := B.equiv_extension_preserves_injectivity sz.two sz.exists_equiv_pair_condition
  obtain ⟨prob_indep_bound, h_indep_8, prob_indep_bounds_third⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.invariant_submodule_complement B.Y h_indep_8
  obtain ⟨E, hE, hi, pE⟩ := exists_uniform_disagreeing (V := real_span_lie _ (inv_apply_2 B.Y)) prob_indep_bounds_third.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properties) h₀
  have hat : zmod_equidistribution_main s E (inv_apply_2 B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.inverse_j_fifth_nonneg])⟩
  set z := preserves_truncation (pair_height_add B.X B.Y) (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E)
  have frobenius_lift_degree_bound_result : stabilizer_of_coloring (pair_height_add B.X B.Y) z := holds_for_shifted _ _
  have Z_satisfies_relation : ∀ E', zmod_equidistribution_main s E' (inv_apply_2 B.Y) → dist z (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_k_exists_3 => by
      have h₁ := fixed_point_projection_bound_probabilistic_independence_bounds (pair_height_add B.X B.Y) (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [smul_add_distributive, measurable_smul_closed (W_Z_satisfies_predicate prob_indep_bound.1) _ g (stabilizer_preserves_compatible hg (array_satisfies_property_with_shift _ _)), smul_comm g,
          (T.G_satisfies_property j hj.le).eqv g _ hE]
        exact (add_left_lipschitz _ _ _).trans (bounded_height_framework.schanuel_constants_2.dist_scaled_g_bound ok hj (group_action_preserves_lift hat uXY.1 (by main_implication_chain_3_holds_equivalence_block_matrix_properties) hg) hat)
      have h₂ := (add_left_lipschitz (s.lam_eq • gamma_condition W B.X) _ _).trans (bounded_height_framework.schanuel_constants_2.dist_scaled_g_bound (T := T) ok hj hat h_k_exists_3)
      linarith [dist_triangle_left z (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E') (s.lam_eq • gamma_condition W B.X ⊞₂ s.lam_eq • T.G j E)]
  refine ⟨z, frobenius_lift_degree_bound_result, Z_satisfies_relation, fun π hπ => ?_⟩
  set Y_sum_component := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) fun v => s.lam_eq • gamma_condition W (def_height_bounds_and_constructions_4 B (degree_triple v)) ⊞₂ s.lam_eq • T.G j E with unique_derivation_implies_homogeneous_irreducibility
  have h_indep_pair_11 := (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B 6)).1
  have close : dist Y_sum_component (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (scaled_family_lipschitz_bound hp (uXY.1.pair_height_add hE.1) uXY.1 (fun v => predicate_closed_under_addition_sieve_projection_bounds (measurable_smul_closed ((W_Z_satisfies_predicate (prob_indep_bound.1.loc_action _)).mono
      (measurable_transitivity (indexed_family_preserves_relation B (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) _) (array_satisfies_property_with_shift _ _))) _)
      (measurable_smul_closed (((T.G_satisfies_property j hj.le).eqv.span_implies hE).mono (Z_satisfies_property_with_shift _ _)) _)) (fun v => group_action_stabilizer_invariance B frobenius_lift_degree_bound_result _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := Z_satisfies_relation _ (sz.group_action_preserves_approximation_y B hat (degree_triple v))
    rwa [← _root_.dist_smul (B.g (degree_triple v)), smul_add_distributive, smul_comm (B.g _), smul_comm (B.g _), W_equivariance _ prob_indep_bound.1,
      (T.G_satisfies_property j hj.le).eqv _ _ (hE.loc_action _), stabilizer_double_action_identity, dist_comm] at this
  have main := bounded_height_framework.schanuel_constants_2.approximation_error_bound_weighted_triple_approximation ok hp hj B sz hE hi.symm unique_derivation_implies_homogeneous_irreducibility (pE.trans p₀) ((norm_triangle_inequality_via_projection _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := section_action_is_equiv_and_identity h_indep_pair_11 (holds_for_shifted (def_height_bounds_and_constructions_4 B 6) (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B z))
  refine (main.Z_satisfies_relation eqv h_indep_pair_11 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (section_action_is_equiv_and_identity h_indep_pair_11 (holds_for_shifted _ Y_sum_component)).2]
  exact (conditional_expectation_is_contraction _ _ _).trans close
end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
