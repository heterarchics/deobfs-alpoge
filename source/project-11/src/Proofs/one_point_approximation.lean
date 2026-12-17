module

public import Proofs.onepoint_embedding_gl2
public import Proofs.projective_line_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform

def scaled_approximation (X : full_equivalence_data a) (j : ℕ) (c : pair_with_step_bound M) (v : finsupp_zmod_p p) : M.F :=
  (lift_to_probabilistic_independence_bounds fun s => X.F (param_to_point v s)).proj_map_x j (0 : K) c
structure approximation_conditions_one_point_action_gl_transform (X : full_equivalence_data a) (j : ℕ) (c : pair_with_step_bound M) (η : ℝ) : Prop where
  inv : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z = c.z ∧ a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z' = c.z'
  step_bound_transfer : ∀ x, X.pairwise_condition_abbreviation 0 x → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' x
  of_target : dist (((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  valuation_inequality_via_constant_substitution : dist (((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem construction_well_defined {n n' m m' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    choose_valuation_data p h j θ ϱ = choose_valuation_data p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem approximation_exists_one_point_action_gl_transform (hM : M.top_val = 1) (X : full_equivalence_data a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    approximation_conditions_one_point_action_gl_transform X j (choose_valuation_data p X.H_dominates_image j θ ϱ) (dist (X.f 0) ((X.f 0).truncate_step ϱ) + 2 / p ^ j) := by
  have Q : (chain_threshold_structure.iterated_frobenius K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => z_components_approximate_n X.H_dominates_image j θ ϱ, ?_, ?_⟩
  · have H_dominates_image := (isometry_preserves_relation_iff (a.hom (reindex_hom_x p nat_succ_embedding g)) (a.log_cubed_bound _ Unit)).2 X.H_dominates_image
    have h := construction_commutes_with_homomorphism (p := p) X.H_dominates_image j θ ϱ _ _ H_dominates_image
    rw [construction_well_defined (p := p) H_dominates_image X.H_dominates_image (action_fixes_f_zero X g) (action_fixes_h_zero X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (distance_bound_for_construction X.H_dominates_image j θ ϱ hM hθ).1
  · rw [Q]; exact (distance_bound_for_construction X.H_dominates_image j θ ϱ hM hθ).2

variable (X : full_equivalence_data a) (j : ℕ) (c : pair_with_step_bound M)
theorem scaled_approx_unfold : scaled_approximation X j c (e p 0) = (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)).proj_map_x j (0 : K) c := by rw [scaled_approximation, zero_eq_x]
theorem weight_sum_identity_one_point_action_gl_transform : norm_from_origin X.compose_with_map = norm_at_infty fun s => X.F (one_point_to_finsupp s) := rfl
theorem scalar_invariance_one_point_action_gl_transform {r : ZMod p} (hr : r ≠ 0) (v : finsupp_zmod_p p) : scaled_approximation X j c (r • v) = scaled_approximation X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_gl_scaling_fixing_infinity hr
  simp only [scaled_approximation, scaling_gl2_compat_F X hr h₁ h₂]
  rw [← ring_hom_preserves_zero_in_zmod (p := p), cocycle_gl_action_equivariance (fun s => X.F (param_to_point v s)), h₂, mul_zero]
theorem at_identity_one_point_action_gl_transform_2 : (scaled_approximation X j c (e p 0)).C_measure_equals = X.compose_with_map.C_measure_equals := by rw [scaled_approx_unfold, cocycle_value_at_infinity, compose_with_map]
theorem at_identity_one_point_action_gl_transform_3 : norm_from_origin (scaled_approximation X j c (e p 0)) = norm_from_origin X.compose_with_map := by rw [scaled_approx_unfold, cocycle_degree_formula, weight_sum_identity_one_point_action_gl_transform]
theorem vanishes_one_point_action_gl_transform : (scaled_approximation X j c (e p 0)).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, at_identity_one_point_action_gl_transform_2, ← step_function_structure_entropy_decomposition_determinant.step_mean, compose_with_map, lift_component_sum]
  exact Finset.sum_eq_zero fun s _ => X.f_d_valuation_zero (one_point_map_nonzero_probabilistic_independence_bounds s)
theorem distance_preserved_one_point_action_gl_transform (A : ℝ≥0) : dist (scaled_approximation X j c (e p 0)) ((scaled_approximation X j c (e p 0)).truncate_step A) =
    dist X.compose_with_map (X.compose_with_map.truncate_step A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, at_identity_one_point_action_gl_transform_2]
theorem sum_bound_via_homomorphism (θ : ℝ) (ϱ : ℕ) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) {n n' : N.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (finite_strict_complete_distance.cone_maps_to_cone φ hφ x)) : ∑ s, inner_product_form (finite_strict_complete_distance.cone_maps_to_cone φ hφ (X.F (one_point_to_finsupp s))) n ≤
      inner_product_form (finite_strict_complete_distance.cone_maps_to_cone φ hφ (scaled_approximation X j (choose_valuation_data p X.H_dominates_image j θ ϱ) (e p 0))) n := by
  have H_dominates_image := (isometry_preserves_relation_iff φ hφ).2 X.H_dominates_image
  obtain ⟨hz, hz'⟩ := construction_commutes_with_homomorphism (p := p) X.H_dominates_image j θ ϱ φ hφ H_dominates_image
  rw [scaled_approx_unfold, transfer_cocycle_compatibility _ _ _ _ φ hφ _ hz hz']
  exact cocycle_norm_sum_bound _ _ _ (z_components_approximate_n H_dominates_image j θ ϱ (symmetric_relation_transfer H_dominates_image hn (hk _) (hk _)).1)

namespace approximation_conditions_one_point_action_gl_transform
variable {X j c} {η : ℝ} (h : approximation_conditions_one_point_action_gl_transform X j c η)
include h
theorem equivariance_under_group (g : eventually_basis_fixing_subgroup p) {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (scaled_approximation X j c v) = scaled_approximation X j c (g.1 v) := by
  rw [scaled_approximation, group_action_on_matroid.to_module_map, transfer_cocycle_compatibility _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, scaled_approximation]
  congr 2
  funext s
  exact (X.module_map_equiv _ _ (onepoint_nonzero_of_nonzero boolean_component_weight s)).trans (congrArg X.F (inverse_gl_commutes_with_onepoint g v s))
theorem rank_by_counting_less {Z : M.F} (morphism_evaluation_at_points : X.pairwise_condition_abbreviation 0 Z) : ∑ s, inner_product_form (X.F (one_point_to_finsupp s)) Z ≤ inner_product_form (scaled_approximation X j c (e p 0)) Z := by
  rw [scaled_approx_unfold]; exact cocycle_norm_sum_bound _ _ _ (h.step_bound_transfer Z morphism_evaluation_at_points)
theorem quadratic_form_and_relation : inner_product_form (scaled_approximation X j c (e p 0)) X.V = (p + 1) * norm_from_origin (X.f 0) ^ 2 ∧ sieve_parameter_conditions X.V X.V' (scaled_approximation X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := cocycle_norm_exact_on_congruent j (0 : K) X.v_and_v_prime_orthogonal (V_Vprime_F_relation X) (h.step_bound_transfer _ (pairwise_condition_holds_for_V X))
    (h.step_bound_transfer _ (pairwise_condition_holds_for_V_prime X))
  rw [← scaled_approx_unfold] at eq par
  simp only [pairing_F_with_V_eq_square, sum_const_onePoint_zmod_p] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem convexity_inequality {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' y) : negative_inner_sum (X.f 0) (X.h 0) y ≤ 2 * η * norm_from_origin y := by
  set δ := ((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹
  have par : sieve_parameter_conditions (δ • c.z) (δ • c.z') y := sieve_parameter_conditions.subrelation_scalar_mult ((c.H_dominates_image.step_decomposition_iff y).1 hy) δ
  have h₁ := (bregman_one_sided_lipschitz y _ _).trans (mul_le_mul_of_nonneg_left h.of_target (norm_nonneg_normed_cone_structure_2 y))
  have h₂ := (bregman_one_sided_lipschitz y _ _).trans (mul_le_mul_of_nonneg_left h.valuation_inequality_via_constant_substitution (norm_nonneg_normed_cone_structure_2 y))
  rw [sieve_parameter_conditions] at par
  rw [negative_inner_sum]; linarith
theorem height_bound_at_construction : negative_inner_sum (X.f 0) (X.h 0) (scaled_approximation X j c (e p 0)) ≤ 2 * η * norm_from_origin X.compose_with_map := by
  rw [← at_identity_one_point_action_gl_transform_3 X j c]; exact h.convexity_inequality (transcendental_extension_transcendental_valuation_approximation_2.proj_map_integrality _ _ _ _)
theorem inner_product_H0_f1 : inner_product_form (scaled_approximation X j c (e p 0)) (X.f 1) =
    inner_product_form (scaled_approximation X j c (e p 0)) (X.h 0) + (p + 1) * norm_from_origin (X.f 0) ^ 2 := by
  rw [f_one_eq_h_zero_join_V, sieve_parameter_conditions.inner_add_le_right X.v_and_v_prime_orthogonal (V_Vprime_h0_relation X) h.quadratic_form_and_relation.2, h.quadratic_form_and_relation.1]
theorem height_invariance_f0_f1 :
    negative_inner_sum (X.f 1) (X.h 1) (scaled_approximation X j c (e p 0)) = negative_inner_sum (X.f 0) (X.h 0) (scaled_approximation X j c (e p 0)) := by
  have par := h.quadratic_form_and_relation.2
  rw [negative_inner_sum, negative_inner_sum, h.inner_product_H0_f1, h_one_eq_f_zero_join_Vprime,
    sieve_parameter_conditions.inner_add_le_right ((add2_comm _ _).trans X.v_and_v_prime_orthogonal) (V_Vprime_f0_relation X).symm par.symm, ← h.quadratic_form_and_relation.1]
  rw [sieve_parameter_conditions] at par
  linarith
theorem height_f2_nonpositive : negative_inner_sum (X.f 2) (X.h 2) (scaled_approximation X j c (e p 0)) ≤ 0 := by
  have h₁ := h.rank_by_counting_less (f_zero_in X 2)
  have h₂ := h.rank_by_counting_less (h_zero_in X 2)
  simp only [pairing_F_with_f_two_is_zero, pairing_F_with_h_two_is_zero, Finset.sum_const_zero] at h₁ h₂
  rw [negative_inner_sum]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem nonneg_s : 0 ≤ η := dist_nonneg.trans h.of_target
theorem eval_with_bound (i : ℕ) (hi : i ≤ 2) : negative_inner_sum (X.f i) (X.h i) (scaled_approximation X j c (e p 0)) ≤ 2 * η * norm_from_origin X.compose_with_map := by
  have := h.nonneg_s
  have := norm_nonneg_normed_cone_structure_2 X.compose_with_map
  interval_cases i
  · exact h.height_bound_at_construction
  · exact h.height_invariance_f0_f1.trans_le h.height_bound_at_construction
  · exact h.height_f2_nonpositive.trans (by positivity)
theorem quadratic_sum_bound : |inner_product_form (scaled_approximation X j c (e p 0)) (X.f 0) + inner_product_form (scaled_approximation X j c (e p 0)) (X.f 1) - (p + 1) * norm_from_origin (X.f 0) ^ 2| ≤
    2 * η * norm_from_origin X.compose_with_map := by
  have h₁ := h.height_bound_at_construction
  have h₂ := X.H_dominates_image.mirror_inner_product_nonpos (scaled_approximation X j c (e p 0))
  rw [negative_inner_sum] at h₁
  rw [h.inner_product_H0_f1, abs_le]
  constructor <;> linarith
end approximation_conditions_one_point_action_gl_transform

theorem evaluation_map_equality (Y : full_equivalence_data a) (s : OnePoint (ZMod p)) :
    transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (Y.F (one_point_to_finsupp s)) (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) =
      transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (0 : K) (Y.f 0) (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := weighted_commutes_with_renaming (a := a) s
  have to_multilinear_map : (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)).hom (a.hom g) (a.log_cubed_bound g Unit) =
      (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)).F_gl_action_compat (γ.map (algebraMap (ZMod p) K)) := by
    rw [← product_commutes_with_hom, ← product_gl_equivariance]
    exact congrArg lift_to_probabilistic_independence_bounds (funext (hg X))
  have label : finite_strict_complete_distance.cone_maps_to_cone (a.hom g) (a.log_cubed_bound g Unit) (Y.f 0) = Y.F (one_point_to_finsupp s) := by
    rw [← h₀, ← hg Y, at_zero_is_e0, group_action_on_matroid.to_module_map]
  rw [← transcendental_extension_transcendental_valuation_approximation_2.eval_invariant_under_hom _ (0 : K) (Y.f 0) (a.hom g) (a.log_cubed_bound g Unit), to_multilinear_map, label, (transcendental_extension_transcendental_valuation_approximation_2.gl_action_invariance_martingale_evaluation_projection_properties_2 _ 0 _ _ _).2.2,
    ← ring_hom_preserves_zero_in_zmod (p := p), ← embedding_commutes_with_GL2_action, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem distance_equals_norm {Y : full_equivalence_data a} (hY : X.pairwise_condition_abbreviation 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (one_point_to_finsupp s)) (Y.F (one_point_to_finsupp s)) = norm_from_origin (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := exists_gl_mapping_infinity_to_onepoint s
  have H_dominates_image : X.h 0 ⊞₂ X.f 0 = 0 := (add2_comm _ _).trans X.H_dominates_image
  rw [← hg, ← X.module_map_equiv g _ (basis_ne_zero_x 0), ← Y.module_map_equiv g _ (basis_ne_zero_x 0), group_action_on_matroid.to_module_map, group_action_on_matroid.to_module_map, (linear_map_is_isometry _ _).dist_eq,
    ← sieve_parameter_conditions.shift_isometry H_dominates_image (f0_h0_fi_relation X 0).symm (sieve_parameter_conditions.symm ((X.H_dominates_image.step_decomposition_iff _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.H_dominates_image, norm_from_origin]
variable {X j c} in
theorem approximation_conditions_one_point_action_gl_transform.block_to_move {η : ℝ} (h : approximation_conditions_one_point_action_gl_transform X j c η) {Y : full_equivalence_data a} (hY : X.pairwise_condition_abbreviation 0 (Y.f 0)) :
    Y.scaled_width_nnreal ≤ X.scaled_width_nnreal + 2 * (p + 1) * inner_product_form (scaled_approximation X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * norm_from_origin (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * norm_from_origin X.compose_with_map := by
  set ξ : linear_recurrence_and_polynomial_bounds p M := lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)
  set δ := ((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹
  have env := ((product_map_compatibility_one_point_action_gl_transform fun s => X.F (one_point_to_finsupp s)).S_difference_bound_by_distance (product_map_compatibility_one_point_action_gl_transform fun s => Y.F (one_point_to_finsupp s))).2
  simp only [product_dual_action_formula, sum_reindexing_one_point, finSum_toOnePoint_eval, evaluation_map_equality, distance_equals_norm X hY, sum_const_onePoint_zmod_p, product_norm_eq] at env
  have S := norm_nonneg_normed_cone_structure_2 X.compose_with_map
  have h7 := ξ.functional_bound_main j (0 : K) c (Y.f 0)
  rw [stabilizer_fixes_point c (h.step_bound_transfer _ hY), ← scaled_approx_unfold, dist_symm_normed_cone_structure] at h7
  have realized_L_lipschitz := ξ.difference_bound_sqrt (0 : K) (δ • c.z) (X.f 0)
  rw [product_norm_eq, ← weight_sum_identity_one_point_action_gl_transform] at realized_L_lipschitz
  have h_error_bound_2 := bregman_one_sided_lipschitz (scaled_approximation X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := shift_isometry (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [at_identity_one_point_action_gl_transform_3] at h_error_bound_2
  have con : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (0 : K) (Y.f 0) ξ - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (0 : K) (X.f 0) ξ ≤
      inner_product_form (scaled_approximation X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * norm_from_origin X.compose_with_map := by
    nlinarith [mul_le_mul_of_nonneg_right h.of_target S, mul_le_mul_of_nonneg_left (box.trans h.valuation_inequality_via_constant_substitution) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [scaled_width_nnreal, scaled_width_nnreal, weight_sum_identity_one_point_action_gl_transform Y, weight_sum_identity_one_point_action_gl_transform X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
