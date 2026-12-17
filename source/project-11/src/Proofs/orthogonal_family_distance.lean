module

public import Proofs.cross_orthogonality_relations
public import Proofs.coefficient_vanishing_identities
public import Proofs.star_frobenius_lift
import Proofs.group_action_height_invariance
import Proofs.hat_element_pairing_witness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
open normed_smul_metric_space katet_metric_space full_equivalence_data shifted_map_pairing_identities

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {d : equivariant_matroid_morphism a b} {X Y : full_equivalence_data a}
  {X' : full_equivalence_data b} (Φ : approximation_structure_probabilistic_independence_bounds Y 0) {B : measure_supported_on_interval_with_add_smul_inner_product_axioms X'} {γ : bounded_measurable_function (p := p)}

theorem distance_bound_shifted {Y' : full_equivalence_data b} (hY : d.perm_preserves_agreement_sets Y Y') :
    d.to_module_map Φ.interleaved_element_construction = d.to_module_map Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := triple_relation_preservation d.tosubmodule_morphism hY.step_bound_transfer (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.coefficients_vanish_at_b Φ Φ.eval_with_bound).1
  rw [hY.2, approximation_structure_probabilistic_independence_bounds.interleaved_element_construction, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, d_map_add, d_map_smul]
  rw [d_map_smul, bregman_smul_right, bregman_smul_right, h.2.2]
theorem signature_distance_bound {Y' : full_equivalence_data b} (hY : d.perm_preserves_agreement_sets Y Y') :
    d.to_module_map Φ.sig = d.to_module_map Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := morphism_preserves_V_fields hY
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map Y.V) (d.to_module_map Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.v_and_v_prime_orthogonal
  have h := triple_relation_preservation d.tosubmodule_morphism H_dominates_image Φ.complement_eventually.1
  rw [← h₂, approximation_structure_probabilistic_independence_bounds.sig, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, d_map_add, d_map_smul]
  rw [d_map_smul, bregman_smul_right, bregman_smul_right, h.2.2]

variable [IsAlgClosed K] (hM : M.top_val = 1) (hN : N.top_val = 1)
include hN in
theorem successor_distance_property (hX : d.perm_preserves_agreement_sets X X') (hK : Φ.bounded_pairwise_condition X 0) (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X') (i : ℕ) :
    is_orthogonal_family B (i + 1) (d.to_module_map Φ.b) := fun δ => by
  have tail_span := fun t => (B.project_x hN nat_succ_embedding).step_bound_transfer hN ((d.to_module_map Φ.b).step t) (fun v φ hφ boolean_component_weight => by
    have H_dominates_image := relation_F_H_nonvanishing X' hφ boolean_component_weight
    change step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X'.F (lmap_domain_finsupp nat_succ_embedding v)) (X'.H (comap_domain_linear nat_succ_embedding φ)) _
    rw [hX.F (embedding_preserves_nonzero_shifted_map_pairing_identities_2 nat_succ_embedding (nonzero_functional_implies_nonzero_vector boolean_component_weight)), hX.H (hφ.comap_domain_linear nat_succ_embedding)] at H_dominates_image ⊢
    exact (triple_relation_preservation d.tosubmodule_morphism H_dominates_image ((hK.coefficients_vanish_at_b Φ).2 v φ hφ boolean_component_weight).1).1 t) δ (e p i) (dual_eval_map p i)
    (dual_basis_finite_support i) (by simp)
  simp only [B.embedding_map_fiber_eq, reindex_f_eq, reindex_h_eq, nat_succ_embedding_apply] at tail_span
  exact ⟨fun t => by rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, (tail_span t).1, (tail_span t).2, add_zero],
    galois_descent_heights.pairing_step_vanishing (fun t => (tail_span t).1) (f_d_valuation_zero _ (basis_ne_zero_x _))⟩

include hM in
theorem quadratic_form_decomposition_orthogonal_family_cross_orthogonality {P : N.F} (h0 : inner_product_form (d.to_module_map Φ.b) P = 0) (h₁ : norm_from_origin P ^ 2 ≤ inner_product_form (d.to_module_map Φ.H₀) P)
    (h₂ : norm_from_origin P ^ 2 = (p + 1) ^ 2 * norm_from_origin (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm_from_origin Φ.interleaved_element_construction ^ 2 = Y.S ^ 2 / 2 ∧ d.to_module_map Φ.H₀ = d.to_module_map Φ.b ⊞₂ P ∧ inner_product_form (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) = inner_product_form Φ.H₀ Φ.b := by
  have hH : norm_from_origin (d.to_module_map Φ.H₀) ^ 2 = (p + 1) ^ 2 * norm_from_origin (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, Φ.h0_squared_identity, S_squared_formula hM]
  have hw : norm_from_origin (d.to_module_map Φ.b ⊞₂ P) ^ 2 = norm_from_origin Φ.b ^ 2 + norm_from_origin P ^ 2 := by
    rw [norm_add_sq_x, h0, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, mul_zero, add_zero]
  have hb : inner_product_form Φ.H₀ Φ.b = norm_from_origin Φ.b ^ 2 := pairing_Hj_with_b_equals_b_squared Φ (basis_ne_zero_x 0)
  have h₃ : inner_product_form Φ.H₀ Φ.b ≤ inner_product_form (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) := distance_increases_under_map_probabilistic_independence_bounds _ _ _
  have h₄ := inner_add_le_right (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) P
  have h₅ := Φ.norm_squared_b_expansion
  have h₆ := Φ.half_S_squared_le_norm hM
  have eq : d.to_module_map Φ.H₀ = d.to_module_map Φ.b ⊞₂ P := norm_eq_of_inequality (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, inner_self_eq_norm_sq_normed_cone_structure_2] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem sum_type_reassoc {u : N.F} (h₁ : is_orthogonal_family B 1 u) :
    u ⊞₂ (B.invariant_extends_to_all_levels γ.ceil_power_op).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.invariant_extends_to_all_levels γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.invariant_extends_to_all_levels γ).h 0 ⊞₂ B.tag_of γ.op_a γ.op_b 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (h_component_orthogonal_family B γ zero_ne_one).smul t
  have o := (f_h_dependent (B.invariant_extends_to_all_levels γ) 1).symm
  have h_is_pull_family_2 := f_h_dependent (B.invariant_extends_to_all_levels γ.ceil_power_op) 1
  have bound_upper_root_height_bounds_3 := o.mirror_smul_pair (relation_preserves_f (B.Le_implies_mem γ.ceil_power_op γ) 1 1).symm t
  have step_bound_transfer : ∀ {v}, is_orthogonal_family B 1 v → _ := fun h => o.mirror_smul_pair (h γ).1.symm t
  rw [← smul_component_bounds, V', smul_sup_x, ← (o.smul t).add_assoc_under_relation ((o.smul t).mirror_add (step_bound_transfer h₁) bound_upper_root_height_bounds_3) (step_bound_transfer hl),
    ← (o.smul t).add_assoc_under_relation (step_bound_transfer (h₁.box hl)) bound_upper_root_height_bounds_3, add2_comm _ (t • (B.invariant_extends_to_all_levels γ).h 0),
    ← h_is_pull_family_2.add_assoc_under_relation (hl _).1 (h₁ _).1, add2_comm (t • (B.invariant_extends_to_all_levels γ).h 0)]

include hM hN in
theorem existence_of_gamma (hX : d.perm_preserves_agreement_sets X X') (hK : Φ.bounded_pairwise_condition X 0) (hγ : d.perm_preserves_agreement_sets Y (B.invariant_extends_to_all_levels γ))
    (h₁ : norm_from_origin ((B.invariant_extends_to_all_levels γ.ceil_power_op).f 1) ^ 2 ≤ inner_product_form (d.to_module_map Φ.H₀) ((B.invariant_extends_to_all_levels γ.ceil_power_op).f 1))
    (h₂ : norm_from_origin ((B.invariant_extends_to_all_levels γ.ceil_power_op).f 1) ^ 2 = (p + 1) ^ 2 * norm_from_origin (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm_from_origin Φ.interleaved_element_construction ^ 2 = Y.S ^ 2 / 2 ∧ d.to_module_map Φ.H₀ = d.to_module_map Φ.b ⊞₂ (B.invariant_extends_to_all_levels γ.ceil_power_op).f 1 ∧
      inner_product_form (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) = inner_product_form Φ.H₀ Φ.b ∧ d.to_module_map Φ.sig = d.to_module_map Φ.interleaved_element_construction ⊞₂ B.tag_of γ.op_a γ.op_b 1 ∧
      ∀ δ i, 1 ≤ i → (B.invariant_extends_to_all_levels δ).pairwise_condition_abbreviation i (d.to_module_map Φ.interleaved_element_construction) ∧ inner_product_form (d.to_module_map Φ.interleaved_element_construction) ((B.invariant_extends_to_all_levels δ).f i) = 0 := by
  have hb := successor_distance_property Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := quadratic_form_decomposition_orthogonal_family_cross_orthogonality Φ hM (hb 0 γ.ceil_power_op).2 h₁ h₂
  have e₄ := distance_bound_shifted Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [signature_distance_bound Φ hγ, e₂, e₄, sum_type_reassoc (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((h_component_orthogonal_family B γ (Nat.succ_ne_zero i).symm).smul _) δ

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
