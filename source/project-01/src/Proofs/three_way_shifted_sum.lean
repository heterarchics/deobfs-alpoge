module
public import Proofs.tail_sum_decomposition
public import Proofs.measurable_independence

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {x y z : reduction_structure_residue_map_module_structure W n}

private def triangular_map (x y z : reduction_structure_residue_map_module_structure W n) (A D Z : product_finite_type → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) {A D Z : product_finite_type → ZMod (p ^ n)} (h : renaming_stabilizer_and_projections.independent_pair_structure A D Z) (morphism_evaluation_at_points : proper_analytic_action_data Z)
include hx hy hz h morphism_evaluation_at_points

private theorem three_way_shifted_sum_assoc_left : triangular_map x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (isometry_and_assoc_independent h.indA (hx.phi_satisfies_property A h.proper_action_data) (hx.eqv.holds_operator_norm_indicator_properties h.proper_action_data) ((hy.eqv.holds_operator_norm_indicator_properties h.proper_action_data_2).mono (renaming_stabilizer_and_projections.relation_left_projection D Z))
    ((hz.holds_operator_norm_indicator_properties morphism_evaluation_at_points).mono (renaming_stabilizer_and_projections.relation_right_projection D Z))).2

private theorem three_way_shifted_sum_assoc_right : triangular_map x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [three_way_shifted_sum_assoc_left hx hy hz h morphism_evaluation_at_points, add2_comm (x A)]
  exact (isometry_and_assoc_independent h.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property D h.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties h.proper_action_data_2)
    ((hx.eqv.holds_operator_norm_indicator_properties h.proper_action_data).mono (renaming_stabilizer_and_projections.relation_left_projection A Z)) ((hz.holds_operator_norm_indicator_properties morphism_evaluation_at_points).mono (renaming_stabilizer_and_projections.relation_right_projection A Z))).2.symm

private theorem shifted_sum_invariant_under_linear_shift_A {κ : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y) :
    triangular_map x y z (fun ω => A ω + κ * D ω) D Z = triangular_map x y z A D Z := by
  rw [three_way_shifted_sum_assoc_left hx hy hz h morphism_evaluation_at_points, three_way_shifted_sum_assoc_left hx hy hz (h.left fun c => κ * c.1) morphism_evaluation_at_points, s A D h.bool_generator]

omit [W.IsDense] hx hy hz in
private theorem shifted_sum_invariant_under_linear_shift_D {κ : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ y z) (A' : product_finite_type → ZMod (p ^ n)) :
    triangular_map x y z A' (fun ω => D ω + κ * Z ω) Z = triangular_map x y z A' D Z := by
  rw [triangular_map, triangular_map, s D Z (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h.proper_action_data_2, morphism_evaluation_at_points, h.derivation_poly_independence_multi⟩)]

private theorem invariant_under_kappa_product {κ κ' : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y) (s' : cone_pairing_decomposition.approx_condition_A κ' y z) :
    triangular_map x y z (fun ω => A ω + κ * κ' * Z ω) D Z = triangular_map x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : renaming_stabilizer_and_projections.independent_pair_structure (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← shifted_sum_invariant_under_linear_shift_D h morphism_evaluation_at_points s', e, shifted_sum_invariant_under_linear_shift_A hx hy hz free morphism_evaluation_at_points s, shifted_sum_invariant_under_linear_shift_D h morphism_evaluation_at_points s',
    shifted_sum_invariant_under_linear_shift_A hx hy hz h morphism_evaluation_at_points (s.mul (-1))]
end Triple

theorem compose_relations_mul (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y)
    (s' : cone_pairing_decomposition.approx_condition_A κ' y z) : cone_pairing_decomposition.approx_condition_A (κ * κ') x z := fun A Z h_free_eval => by
  obtain ⟨hA, morphism_evaluation_at_points, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_free_eval
  obtain ⟨D, h⟩ := renaming_stabilizer_and_projections.free_extension_exists hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := invariant_under_kappa_product hx hy hz h morphism_evaluation_at_points s s'
  rw [three_way_shifted_sum_assoc_right hx hy hz h morphism_evaluation_at_points, three_way_shifted_sum_assoc_right hx hy hz h' morphism_evaluation_at_points] at comm
  have cone := (config_range_nonempty_closed (X := W.M.F) (computable_pair_computable_function_closure_5_2 A Z)).1
  have h_units_action_eq := (hz.holds_operator_norm_indicator_properties morphism_evaluation_at_points).mono (renaming_stabilizer_and_projections.relation_right_projection A Z)
  have cancel := (isometry_and_assoc_independent h.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property D h.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties h.proper_action_data_2)
    (cone.box _ ((hx.eqv.holds_operator_norm_indicator_properties h'.proper_action_data).mono (renaming_stabilizer_and_projections.relation_composition_right (fun c => c.1 + κ * κ' * c.2) (computable_pair_computable_function_closure_5_2 A Z))) _ h_units_action_eq)
    (cone.box _ ((hx.eqv.holds_operator_norm_indicator_properties hA).mono (renaming_stabilizer_and_projections.relation_left_projection A Z)) _ h_units_action_eq)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
