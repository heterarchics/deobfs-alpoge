module

public import Proofs.cone_height_quadratic_form
public import Proofs.probabilistic_extension_pairing
import Proofs.step_function_integration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)
variable {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (c : equivariant_matroid_morphism (a.comp (reindex_hom_x p nat_succ_embedding)) a') (b' : N.F)

def place_type_measure_minkowski_constructions (v : finsupp_zmod_p p) : N.F := c.tochain_transfer_class.to_module_map (Φ.H v) ⊞₂ b'
variable {c b'}
theorem action_commutes_with_construction_shifted_map_pairing_identities (hb' : ∀ g, a'.to_module_map g b' = b') (g : eventually_basis_fixing_subgroup p) {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) :
    a'.to_module_map g (place_type_measure_minkowski_constructions Φ c b' v) = place_type_measure_minkowski_constructions Φ c b' (g.1 v) := by
  unfold place_type_measure_minkowski_constructions
  rw [norm_preserving_map_additive, hb', ← Φ.module_map_eq g v boolean_component_weight]
  exact congrArg (· ⊞₂ b') (c.morphism_equivariance g _).symm
theorem pairing_independence (hb' : ∀ g, a'.to_module_map g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    inner_product_form (place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) (place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp t)) =
      inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (place_type_measure_minkowski_constructions Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := exists_g_two_distinct_points h
  rw [← h₀, ← h₁, ← action_commutes_with_construction_shifted_map_pairing_identities Φ hb' g (basis_ne_zero_x 0), ← action_commutes_with_construction_shifted_map_pairing_identities Φ hb' g (basis_ne_zero_x 1), action_preserves_distance_shifted_map_pairing_identities]
variable (hc : finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class Φ.b b')
include hc
theorem shift_inverse_identity (v : finsupp_zmod_p p) : place_type_measure_minkowski_constructions Φ c b' v ⊞₂ c.tochain_transfer_class.to_module_map Φ.b = c.tochain_transfer_class.to_module_map (Φ.H v) :=
  hc.top_relation.symm.between_add_n_identity (hc.transitive_via _).symm
theorem shifted_map_satisfies_condition (v : finsupp_zmod_p p) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.tochain_transfer_class.to_module_map Φ.b) b' (place_type_measure_minkowski_constructions Φ c b' v) :=
  hc.top_relation.between_add_closed (hc.transitive_via _) hc.top_relation.between_self
theorem pairing_decomposition_shifted_map_pairing_identities (z : M.F) (v : finsupp_zmod_p p) :
    inner_product_form (c.tochain_transfer_class.to_module_map z) (place_type_measure_minkowski_constructions Φ c b' v) =
      inner_product_form (c.tochain_transfer_class.to_module_map z) (c.tochain_transfer_class.to_module_map (Φ.H v)) - inner_product_form z Φ.b := by
  rw [place_type_measure_minkowski_constructions, hc.top_relation.symm.additive_pairing (hc.transitive_via _).symm (hc.transitive_via z).symm]
  linarith [(hc.top_relation.step_partition_characterization _).1 (hc.transitive_via z), hc.invariant_x z]
theorem pairing_with_base_is_zero {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : inner_product_form (place_type_measure_minkowski_constructions Φ c b' v) (c.tochain_transfer_class.to_module_map Φ.b) = 0 := by
  rw [inner_symm_normed_cone_structure, pairing_decomposition_shifted_map_pairing_identities Φ hc, inner_symm_normed_cone_structure (c.tochain_transfer_class.to_module_map Φ.b), hc.invariant_x, quadratic_form_at_base_point Φ boolean_component_weight, norm_sq_eq_sq_norm, sub_self]
theorem norm_squared_identity_shifted_map_pairing_identities_3 {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) :
    norm_from_origin (place_type_measure_minkowski_constructions Φ c b' v) ^ 2 = norm_from_origin Φ.H₀ ^ 2 - norm_from_origin Φ.b ^ 2 := by
  rw [place_type_measure_minkowski_constructions, norm_sq_expansion, inverse_isometry_preserves_norm, H_phi_equals_f0 Φ boolean_component_weight, (antipodal_properties hc.top_relation).1, inverse_isometry_preserves_norm]
  linarith [(hc.top_relation.step_partition_characterization _).1 (hc.transitive_via (Φ.H v)), hc.invariant_x (Φ.H v), quadratic_form_at_base_point Φ boolean_component_weight]
theorem coboundary_value_zero : (place_type_measure_minkowski_constructions Φ c b' (e p 0)).step_mean = 0 := by
  rw [place_type_measure_minkowski_constructions, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hc.top_relation.step_mean, inverse_isometry_preserves_probabilistic_independence_bounds_2, inverse_isometry_preserves_probabilistic_independence_bounds_2, base_and_height_same_norm]
  exact add_neg_cancel _
theorem coboundary_pairing_nonpositive (hb' : ∀ g, a'.to_module_map g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) ξ = ξ) : inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, product_valuation_bound_relation_valuation_construction⟩ := Φ.H_property.limit_invariant_under_embedding ⟨(k + ·), add_right_injective k⟩
  refine nonpositive_limit_under_growth_bound (ξ := ξ) (x := fun i => place_type_measure_minkowski_constructions Φ c b' (e p (k + i)))
    (fun n => (hx.partial_sum_squared_bound_module (product_valuation_bound_relation_valuation_construction ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← action_preserves_distance_shifted_map_pairing_identities a' (swap_as_eventually_basis_fixing_element p 0 (k + i)), action_commutes_with_construction_shifted_map_pairing_identities Φ hb' _ (basis_ne_zero_x 0), swap_action_on_basis,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem coboundary_pairing_two_points_nonpositive (hb' : ∀ g, a'.to_module_map g b' = b') :
    inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (place_type_measure_minkowski_constructions Φ c b' (e p 1)) ≤ 0 :=
  coboundary_pairing_nonpositive Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [action_commutes_with_construction_shifted_map_pairing_identities Φ hb' _ (basis_ne_zero_x 1), swap_action_on_basis, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem coboundary_pairing_decomposition {x x' : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hb : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' Φ.b) {v : finsupp_zmod_p p}
    (hH : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' (Φ.H v)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.tochain_transfer_class.to_module_map x) (c.tochain_transfer_class.to_module_map x') (place_type_measure_minkowski_constructions Φ c b' v) ∧
      inner_product_form (place_type_measure_minkowski_constructions Φ c b' v) (c.tochain_transfer_class.to_module_map x) = inner_product_form (Φ.H v) x - inner_product_form Φ.b x := by
  obtain ⟨o, -, kb'⟩ := morphism_preserves_relations hc ho hb
  obtain ⟨scaled_k_pow8, d_n_times_sum_squared_plus_one, -⟩ := relation_triple_preserved_under_embedding _ o hH
  refine ⟨o.between_add_closed scaled_k_pow8 kb', ?_⟩
  rw [place_type_measure_minkowski_constructions, inner_symm_normed_cone_structure, o.weight_self_box_sum scaled_k_pow8 kb', inner_symm_normed_cone_structure (c.tochain_transfer_class.to_module_map x), d_n_times_sum_squared_plus_one, inner_symm_normed_cone_structure Φ.b]
  linarith [(hc.top_relation.step_partition_characterization _).1 (hc.transitive_via x), hc.invariant_x x]
theorem spectral_norm_bound [IsAlgClosed K] (hM : M.top_val = 1) (hl : X.pairwise_condition_abbreviation 0 Φ.H₀) (t : ℝ≥0) :
    norm_at_infty (fun s => Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0) ^ 2 ≤ norm_at_infty (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) ^ 2 +
      (p + 1) ^ 2 * (norm_from_origin Φ.b ^ 2 + t ^ 2 * norm_from_origin (X.f 0) ^ 2 - 2 * t * inner_product_form Φ.b (X.f 0)) := by
  have set_def := dual_pair_predicate_holds X 0
  have index_degree := cone_membership_of_base Φ hl
  obtain ⟨o, h_map_preserves, kb'⟩ := morphism_preserves_relations hc set_def index_degree
  have o' := o.symm.smul t
  have par := fun {z} (k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.tochain_transfer_class.to_module_map (X.h 0)) (c.tochain_transfer_class.to_module_map (X.f 0)) z) =>
    (o.symm.witness_equivalence_under_condition.1 k).relation_smul_left t
  have bound_upper_root_height_bounds_3 := fun s => coboundary_pairing_decomposition Φ hc set_def.symm index_degree.symm (cone_membership_propagates_to_height_j Φ hl (one_point_embedding_nonzero s)).symm
  obtain ⟨domination_bound, transform_neg_I_smul_composition⟩ := relation_pair_compatibility o' hc.top_relation (par h_map_preserves.symm) (par kb'.symm)
  have b_is_homogeneous : inner_product_form Φ.b (X.h 0) = inner_product_form Φ.H₀ (X.h 0) := by
    linarith [pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 Φ hl, (set_def.step_partition_characterization _).1 index_degree, (set_def.step_partition_characterization _).1 hl]
  have key : ∀ s, c.tochain_transfer_class.to_module_map (Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0) =
      place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s) ⊞₂ (c.tochain_transfer_class.to_module_map Φ.b ⊞₂ t • c.tochain_transfer_class.to_module_map (X.h 0)) := fun s => by
    rw [inverse_isometry_additive_under_condition, inverse_isometry_preserves_smul, ← shift_inverse_identity Φ hc (one_point_to_finsupp s), valid_params_probabilistic_independence_bounds.associativity_x o' (par (bound_upper_root_height_bounds_3 s).1) (par h_map_preserves.symm)]
    rw [inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure,
      (relation_triple_preserved_under_embedding _ o (cone_membership_propagates_to_height_j Φ hl (one_point_embedding_nonzero s))).2.2]
  have hn : norm_from_origin (c.tochain_transfer_class.to_module_map Φ.b ⊞₂ t • c.tochain_transfer_class.to_module_map (X.h 0)) ^ 2 =
      norm_from_origin Φ.b ^ 2 + t ^ 2 * norm_from_origin (X.f 0) ^ 2 - 2 * t * inner_product_form Φ.b (X.f 0) := by
    rw [norm_sq_expansion, inverse_isometry_preserves_norm, norm_smul_nnreal, inverse_isometry_preserves_norm, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure (c.tochain_transfer_class.to_module_map Φ.b),
      hc.invariant_x, inner_symm_normed_cone_structure (X.h 0), (antipodal_properties set_def).1]
    linear_combination 2 * (t : ℝ) * (set_def.step_partition_characterization _).1 index_degree
  have e1 := height_squared_translation_formula ((isometry_preserves_probabilistic_independence_bounds_2 c.tochain_transfer_class).trans hM) (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) domination_bound
    (fun s => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition domination_bound).2 (transform_neg_I_smul_composition _ (par (bound_upper_root_height_bounds_3 s).1)
      (hc.top_relation.witness_equivalence_under_condition.1 (shifted_map_satisfies_condition Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [valid_params_probabilistic_independence_bounds.additive_pairing o' (par h_map_preserves.symm) (par (bound_upper_root_height_bounds_3 s).1), pairing_with_base_is_zero Φ hc (one_point_embedding_nonzero s),
        inner_smul_right_normed_cone_structure, (bound_upper_root_height_bounds_3 s).2, quadratic_form_invariant_on_fixed_points Φ (action_h_zero_is_fixed X) (one_point_embedding_nonzero s), b_is_homogeneous]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (height_monotone_under_map_probabilistic_independence_bounds hM _ _) 2
end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
