module
public import Proofs.tail_sum_induction
public import Proofs.stochastic_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {x y z : divisibility_structure W n}

private def three_way_shifted_sum (x y z : divisibility_structure W n) (A D Z : saturation_set → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) {A D Z : saturation_set → ZMod (p ^ n)}
  (h : renaming_stabilizer_and_projections.independent_pair_structure A D Z) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z)
include hx hy hz h one_point_weighted_sum_probabilistic_independence_bounds

private theorem assoc_left_pairing : three_way_shifted_sum x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_add_indep_eq h.indA (hx.valid_implies_well_formed A h.proper_action_data) (hx.eqv.span_implies h.proper_action_data)
    ((hy.eqv.span_implies h.proper_action_data_3).mono (renaming_stabilizer_and_projections.array_satisfies_property_with_shift D Z))
    ((hz.span_implies one_point_weighted_sum_probabilistic_independence_bounds).mono (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift D Z))).2

private theorem assoc_right_pairing : three_way_shifted_sum x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [assoc_left_pairing hx hy hz h one_point_weighted_sum_probabilistic_independence_bounds, op_commutativity (x A)]
  exact (dist_add_indep_eq h.indep_pair_D_vs_AD_Z (hy.valid_implies_well_formed D h.proper_action_data_3) (hy.eqv.span_implies h.proper_action_data_3)
    ((hx.eqv.span_implies h.proper_action_data).mono (renaming_stabilizer_and_projections.array_satisfies_property_with_shift A Z))
    ((hz.span_implies one_point_weighted_sum_probabilistic_independence_bounds).mono (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift A Z))).2.symm

private theorem invariance_under_left_shift {κ : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y) :
    three_way_shifted_sum x y z (fun ω => A ω + κ * D ω) D Z = three_way_shifted_sum x y z A D Z := by
  rw [assoc_left_pairing hx hy hz (h.left fun q => κ * q.1) one_point_weighted_sum_probabilistic_independence_bounds, assoc_left_pairing hx hy hz h one_point_weighted_sum_probabilistic_independence_bounds, s A D h.equiv_extension_preserves_injectivity]

omit [W.IsDense] hx hy hz in
private theorem invariance_under_right_shift {κ : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ y z)
    (A' : saturation_set → ZMod (p ^ n)) :
    three_way_shifted_sum x y z A' (fun ω => D ω + κ * Z ω) Z = three_way_shifted_sum x y z A' D Z := by
  rw [three_way_shifted_sum, three_way_shifted_sum, s D Z (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h.proper_action_data_3, one_point_weighted_sum_probabilistic_independence_bounds, h.derivation_poly_independence_multi⟩)]

private theorem invariance_under_composite_shift {κ κ' : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y)
    (s' : cone_pairing_decomposition.approx_condition_A κ' y z) :
    three_way_shifted_sum x y z (fun ω => A ω + κ * κ' * Z ω) D Z = three_way_shifted_sum x y z A D Z := by
  have h₁ : renaming_stabilizer_and_projections.independent_pair_structure (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← invariance_under_right_shift h one_point_weighted_sum_probabilistic_independence_bounds s',
    invariance_under_left_shift hx hy hz (h₁.right (κ' * ·)) one_point_weighted_sum_probabilistic_independence_bounds s, invariance_under_right_shift h one_point_weighted_sum_probabilistic_independence_bounds s',
    ← invariance_under_left_shift hx hy hz h₁ one_point_weighted_sum_probabilistic_independence_bounds s]
  congr 1; funext ω; ring

end Triple

theorem transitivity_of_relation (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : cone_pairing_decomposition.approx_condition_A κ x y) (s' : cone_pairing_decomposition.approx_condition_A κ' y z) : cone_pairing_decomposition.approx_condition_A (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨D, hD⟩ := renaming_stabilizer_and_projections.noetherian_nullstellensatz_transfer u ind
  have key := invariance_under_composite_shift hx hy hz hD u' s s'
  rw [assoc_right_pairing hx hy hz (hD.left fun q => κ * κ' * q.2) u', assoc_right_pairing hx hy hz hD u'] at key
  have fix : ∀ F, proper_analytic_action_data F → measurable_wrt F (pair_height_add E E') → stabilizer_of_coloring (pair_height_add E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((hx.eqv.span_implies hF).mono hFE) _ ((hz.span_implies u').mono (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift E E'))
  have c := (dist_add_indep_eq hD.indep_pair_D_vs_AD_Z (hy.valid_implies_well_formed D hD.proper_action_data_3) (hy.eqv.span_implies hD.proper_action_data_3)
    (fix _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (cone_pairing_decomposition.independence_add_scalar_multiple hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (renaming_stabilizer_and_projections.array_satisfies_property_with_shift E E'))).1
  simpa [key] using c

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
