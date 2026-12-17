module
public import Proofs.tail_sum_support_decomp
public import Proofs.stochastic_independence

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {x y z : modular_function_space W n}

private def partial_unit_update (x y z : modular_function_space W n) (A D Z : product_finite_type → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) {A D Z : product_finite_type → ZMod (p ^ n)}
  (h : renaming_stabilizer_and_projections.independent_pair_structure A D Z) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
include hx hy hz h one_point_weighted_sum_probabilistic_independence_bounds

private theorem assoc_left_pairing : partial_unit_update x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_add_indep_eq h.indA (hx.apply_satisfies A h.proper_action_data_3) (hx.eqv.span_implies h.proper_action_data_3)
    ((hy.eqv.span_implies h.proper_action_data_6).mono (renaming_stabilizer_and_projections.indep_left D Z))
    ((hz.span_implies one_point_weighted_sum_probabilistic_independence_bounds).mono (renaming_stabilizer_and_projections.indep_right D Z))).2

private theorem assoc_right_pairing : partial_unit_update x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [assoc_left_pairing hx hy hz h one_point_weighted_sum_probabilistic_independence_bounds, op_commutativity (x A)]
  exact (dist_add_indep_eq h.indep_pair_D_vs_AD_Z (hy.apply_satisfies D h.proper_action_data_6) (hy.eqv.span_implies h.proper_action_data_6)
    ((hx.eqv.span_implies h.proper_action_data_3).mono (renaming_stabilizer_and_projections.indep_left A Z))
    ((hz.span_implies one_point_weighted_sum_probabilistic_independence_bounds).mono (renaming_stabilizer_and_projections.indep_right A Z))).2.symm

private theorem invariance_under_left_shift {κ : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y) :
    partial_unit_update x y z (fun ω => A ω + κ * D ω) D Z = partial_unit_update x y z A D Z := by
  rw [assoc_left_pairing hx hy hz (h.left fun q => κ * q.1) one_point_weighted_sum_probabilistic_independence_bounds, assoc_left_pairing hx hy hz h one_point_weighted_sum_probabilistic_independence_bounds, s A D h.unit_interval_measure]

omit [W.IsDense] hx hy hz in
private theorem invariance_under_right_shift {κ : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ y z)
    (A' : product_finite_type → ZMod (p ^ n)) :
    partial_unit_update x y z A' (fun ω => D ω + κ * Z ω) Z = partial_unit_update x y z A' D Z := by
  rw [partial_unit_update, partial_unit_update, s D Z (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h.proper_action_data_6, one_point_weighted_sum_probabilistic_independence_bounds, h.derivation_poly_independence_multi⟩)]

private theorem invariance_under_composite_shift {κ κ' : ZMod (p ^ n)} (s : cone_pairing_decomposition.approx_condition_A κ x y)
    (s' : cone_pairing_decomposition.approx_condition_A κ' y z) :
    partial_unit_update x y z (fun ω => A ω + κ * κ' * Z ω) D Z = partial_unit_update x y z A D Z := by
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
  obtain ⟨D, hD⟩ := renaming_stabilizer_and_projections.indep_implies_existence_of_decomposition u ind
  have key := invariance_under_composite_shift hx hy hz hD u' s s'
  rw [assoc_right_pairing hx hy hz (hD.left fun q => κ * κ' * q.2) u', assoc_right_pairing hx hy hz hD u'] at key
  have fix : ∀ F, uniform_random_variable F → measurable_wrt F (shifted_pair E E') → stabilizer_of_coloring (shifted_pair E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((hx.eqv.span_implies hF).mono hFE) _ ((hz.span_implies u').mono (renaming_stabilizer_and_projections.indep_right E E'))
  have c := (dist_add_indep_eq hD.indep_pair_D_vs_AD_Z (hy.apply_satisfies D hD.proper_action_data_6) (hy.eqv.span_implies hD.proper_action_data_6)
    (fix _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (cone_pairing_decomposition.independence_add_scalar_multiple hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (renaming_stabilizer_and_projections.indep_left E E'))).1
  simpa [key] using c

end entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
