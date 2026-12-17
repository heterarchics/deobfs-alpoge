import Mathlib
import Proofs.subfield_eval_algebraic_closure
import Proofs.directional_derivative_cocycle
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem witt_vector_local_inverse : hypotheses_imply_local_inverse := by
  intro prove_group_action_analyticity symmetric_matrix_foundation_3 G m _ U f hsep v boolean_component_weight hinj
  obtain ⟨ψ, hψ, h1, -⟩ := symmetric_matrix_foundation_3 _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analytic v boolean_component_weight) _) hinj
  obtain ⟨N, hN, is_open_n, h_weight_cond_3⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, h_one_le_pow⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, extend_action γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((prove_group_action_analyticity G y).2 γ (U.unit_sum_preservation_hypothesis_r3 γ hγ y hy)).1.continuousAt.eventually (is_open_n.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.analytic.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v h_weight_cond_3, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v boolean_component_weight h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ h_weight_cond_3⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := h_one_le_pow y hy h2
  obtain ⟨h5, δ, hδ, reduction_coordinate_height_dichotomy⟩ : extend_action γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, extend_action γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.u_range_countable γ hγ y hy).2⟩
  rw [← (U.u_range_countable γ hγ y hy).2, ← (U.u_range_countable δ hδ _ h5).2]
  exact congrArg U.x (hN _ reduction_coordinate_height_dichotomy)

end theta_series_lie_algebra.good_uniformization_hypotheses
