module

public import Proofs.group_action_height_invariance
public import Proofs.approximation_extension_compatibility
import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)
variable {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (c : equivariant_matroid_morphism (a.comp (reindex_hom_x p nat_succ_embedding)) a') (b' : N.F)

def place_type_measure_minkowski_constructions (v : finsupp_zmod_p p) : N.F := c.tosubmodule_morphism.to_module_map (Φ.H v) ⊞₂ b'
variable {c b'}
theorem shifted_map_equivariance (hb' : ∀ g, a'.to_module_map g b' = b') (g : eventually_basis_fixing_subgroup p) {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) :
    a'.to_module_map g (place_type_measure_minkowski_constructions Φ c b' v) = place_type_measure_minkowski_constructions Φ c b' (g.1 v) := by
  rw [place_type_measure_minkowski_constructions, norm_preserving_map_additive, hb', place_type_measure_minkowski_constructions, ← Φ.module_map_eq g v boolean_component_weight]
  exact congrArg (· ⊞₂ b') (c.iso_map_commutes_with_equiv g _).symm
theorem cross_ratio_constancy (hb' : ∀ g, a'.to_module_map g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    inner_product_form (place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) (place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp t)) = inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (place_type_measure_minkowski_constructions Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_g_for_distinct_one_point_pairs h
  rw [← action_preserves_distance_shifted_map_pairing_identities a' g (place_type_measure_minkowski_constructions Φ c b' (e p 0)), shifted_map_equivariance Φ hb' g (basis_ne_zero_x 0), shifted_map_equivariance Φ hb' g (basis_ne_zero_x 1), hg₀, hg₁]

variable (hc : finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism Φ.b b')
include hc
theorem shift_inverse_identity (v : finsupp_zmod_p p) : place_type_measure_minkowski_constructions Φ c b' v ⊞₂ c.tosubmodule_morphism.to_module_map Φ.b = c.tosubmodule_morphism.to_module_map (Φ.H v) :=
  hc.H_dominates_image.symm.add_right_inv (hc.step_bound_transfer _).symm
theorem shifted_map_satisfies_condition (v : finsupp_zmod_p p) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (c.tosubmodule_morphism.to_module_map Φ.b) b' (place_type_measure_minkowski_constructions Φ c b' v) :=
  hc.H_dominates_image.mirror_add (hc.step_bound_transfer _) hc.H_dominates_image.mirror_point_n_prime
theorem cross_ratio_subtraction_formula (z : M.F) (v : finsupp_zmod_p p) :
    inner_product_form (c.tosubmodule_morphism.to_module_map z) (place_type_measure_minkowski_constructions Φ c b' v) = inner_product_form (c.tosubmodule_morphism.to_module_map z) (c.tosubmodule_morphism.to_module_map (Φ.H v)) - inner_product_form z Φ.b := by
  have h₁ := hc.H_dominates_image.symm.inner_add_le_right (hc.step_bound_transfer (Φ.H v)).symm (hc.step_bound_transfer z).symm
  rw [hc.H_dominates_image.relation_implies_negation (hc.step_bound_transfer z), hc.up_n_eq_low_iff] at h₁
  exact h₁
theorem shifted_map_orthogonality {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : inner_product_form (place_type_measure_minkowski_constructions Φ c b' v) (c.tosubmodule_morphism.to_module_map Φ.b) = 0 := by
  rw [dist_symm_normed_cone_structure, cross_ratio_subtraction_formula Φ hc, dist_symm_normed_cone_structure, inner_self_eq_norm_sq_normed_cone_structure_2]
  exact sub_eq_zero.2 ((hc.up_n_eq_low_iff _).trans (pairing_Hj_with_b_equals_b_squared Φ boolean_component_weight))
theorem norm_squared_identity_shifted_map_pairing_identities_2 {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : norm_from_origin (place_type_measure_minkowski_constructions Φ c b' v) ^ 2 = norm_from_origin Φ.H₀ ^ 2 - norm_from_origin Φ.b ^ 2 := by
  have h₁ := norm_add_sq_x (place_type_measure_minkowski_constructions Φ c b' v) (c.tosubmodule_morphism.to_module_map Φ.b)
  rw [shift_inverse_identity Φ hc, shifted_map_orthogonality Φ hc boolean_component_weight, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, h_phi_norm_eq_f_zero Φ boolean_component_weight] at h₁
  linarith
theorem shifted_map_at_zero_is_zero : (place_type_measure_minkowski_constructions Φ c b' (e p 0)).step_mean = 0 := by
  have h₁ := step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (c.tosubmodule_morphism.to_module_map Φ.b)
  rw [shift_inverse_identity Φ hc, d_map_fst, d_map_fst, b_and_H0_share] at h₁
  linarith
theorem cross_ratio_nonpositive_limit (hb' : ∀ g, a'.to_module_map g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) ξ = ξ) :
    inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, product_valuation_bound_relation_valuation_construction⟩ := Φ.depends_on_union_smul.subsequence_limit_invariant (addRightEmbedding m)
  have hc' : finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism (swap_limit ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [product_valuation_bound_relation_valuation_construction]
  have bound := fun n => (ex.busemann_cesaro_bound_abstract hc' n).trans_eq (mul_comm _ _)
  refine sublinear_norm_implies_nonpositive (ξ := ξ) bound fun i => ?_
  rw [← action_preserves_distance_shifted_map_pairing_identities a' (swap_as_eventually_basis_fixing_element p 0 (i + m)), hm _ (Nat.le_add_left m i), shifted_map_equivariance Φ hb' _ (basis_ne_zero_x 0), swap_map_eval_on_embedding,
    Equiv.swap_apply_left]
  rfl
theorem pairing_bound_under_fixed_point (hb' : ∀ g, a'.to_module_map g b' = b') : inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (place_type_measure_minkowski_constructions Φ c b' (e p 1)) ≤ 0 := by
  refine cross_ratio_nonpositive_limit Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [shifted_map_equivariance Φ hb' _ (basis_ne_zero_x 1), swap_map_eval_on_embedding, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem transformed_pairing_decomposition {x x' : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hb : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x x' Φ.b) {v : finsupp_zmod_p p}
    (hH : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x x' (Φ.H v)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (c.tosubmodule_morphism.to_module_map x) (c.tosubmodule_morphism.to_module_map x') (place_type_measure_minkowski_constructions Φ c b' v) ∧
      inner_product_form (place_type_measure_minkowski_constructions Φ c b' v) (c.tosubmodule_morphism.to_module_map x) = inner_product_form (Φ.H v) x - inner_product_form Φ.b x := by
  obtain ⟨o, -, k⟩ := map_preserves_parallel_and_between hc ho hb
  obtain ⟨k', e, -⟩ := triple_relation_preservation c.tosubmodule_morphism o hH
  refine ⟨o.mirror_add k' k, ?_⟩
  rw [dist_symm_normed_cone_structure, cross_ratio_subtraction_formula Φ hc, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure x]
  exact congrArg (· - _) e

theorem squared_norm_inequality_alg_closed [IsAlgClosed K] (hM : M.top_val = 1) (hl : X.pairwise_condition_abbreviation 0 Φ.H₀) (t : ℝ≥0) :
    norm_at_infty (fun s => Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0) ^ 2 ≤ norm_at_infty (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) ^ 2 +
      (p + 1) ^ 2 * (norm_from_origin Φ.b ^ 2 + t ^ 2 * norm_from_origin (X.f 0) ^ 2 - 2 * t * inner_product_form Φ.b (X.f 0)) := by
  have l := (f_h_dependent X 0).symm
  have lb := (G_preserves_b_from_H0 Φ hl).symm
  have scaled_square_minus_linear_minus_one := fun s : OnePoint (ZMod p) => (G_preserves_Hj_from_H0 Φ hl (one_point_map_nonzero_probabilistic_independence_bounds s)).symm
  obtain ⟨o, index_degree, kb'⟩ := map_preserves_parallel_and_between hc l lb
  have bound_upper_root_height_bounds_3 := fun s => transformed_pairing_decomposition Φ hc l lb (scaled_square_minus_linear_minus_one s)
  have main_composite_vanishing_transfer := o.smul t
  have label : ∀ s, c.tosubmodule_morphism.to_module_map (Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0) =
      place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s) ⊞₂ (c.tosubmodule_morphism.to_module_map Φ.b ⊞₂ t • c.tosubmodule_morphism.to_module_map (X.h 0)) := fun s => by
    rw [← main_composite_vanishing_transfer.add_assoc_under_relation (o.mirror_smul_pair (bound_upper_root_height_bounds_3 s).1 t) (o.mirror_smul_pair index_degree t), shift_inverse_identity Φ hc, d_map_add,
      d_map_smul]
    rw [d_map_smul, bregman_smul_right, bregman_smul_right, (triple_relation_preservation c.tosubmodule_morphism o (scaled_square_minus_linear_minus_one s)).2.1]
  have greedy_orthogonal_outside : ∀ s, inner_product_form (place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) (c.tosubmodule_morphism.to_module_map Φ.b ⊞₂ t • c.tosubmodule_morphism.to_module_map (X.h 0)) = 0 := fun s => by
    have h₁ : inner_product_form Φ.H₀ (X.h 0) = inner_product_form Φ.b (X.h 0) := by
      rw [l.symm.relation_implies_negation hl, l.symm.relation_implies_negation lb.symm, pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 Φ hl]
    rw [o.linear_additivity_under_row_update_invariant index_degree (bound_upper_root_height_bounds_3 s).1 t, shifted_map_orthogonality Φ hc (one_point_map_nonzero_probabilistic_independence_bounds s), (bound_upper_root_height_bounds_3 s).2,
      invariant_vector_equality Φ (action_h_zero_is_fixed X) (one_point_map_nonzero_probabilistic_independence_bounds s), h₁, sub_self, mul_zero, add_zero]
  have level : norm_from_origin (c.tosubmodule_morphism.to_module_map Φ.b ⊞₂ t • c.tosubmodule_morphism.to_module_map (X.h 0)) ^ 2 =
      norm_from_origin Φ.b ^ 2 + t ^ 2 * norm_from_origin (X.f 0) ^ 2 - 2 * t * inner_product_form Φ.b (X.f 0) := by
    rw [norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, l.symm.F_variance_equals_norm,
      (triple_relation_preservation c.tosubmodule_morphism o lb).2.1, l.symm.relation_implies_negation lb.symm]
    ring
  have split := squared_shift_formula ((submodule_invariant_field c.tosubmodule_morphism).trans hM) (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s))
    (main_composite_vanishing_transfer.box hc.H_dominates_image (o.mirror_smul_pair index_degree t) (o.mirror_smul_pair kb' t))
    (fun s => main_composite_vanishing_transfer.triple_relation_sum_preservation hc.H_dominates_image (o.mirror_smul_pair index_degree t) (o.mirror_smul_pair kb' t) (o.mirror_smul_pair (bound_upper_root_height_bounds_3 s).1 t)
      (shifted_map_satisfies_condition Φ hc _)) (Finset.sum_eq_zero fun s _ => greedy_orthogonal_outside s)
  have up := monotone_under_map_probabilistic_independence_bounds hM c.tosubmodule_morphism fun s => Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => norm_at_infty z ^ 2) (funext label)

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
