import Proofs.preconnected_covering_map
import Proofs.smooth_restriction_norm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace preconnectedness_and_covering_pullback
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : structure_with_polynomial_data X n} {J : X → ℂ} {π : X' → X}

private theorem U_V_relation_preserves_pi_bound (h : U.graded_automorphism V J) (hπ : U.degree_d_covering π d) : V.degree_d_covering π d :=
  ⟨hπ.1.mono (refinement_domain_subset h), fun x hx => hπ.2 x (refinement_domain_subset h hx)⟩

private theorem U_V_relation_preserves_p_bound (h : U.graded_automorphism V J) (j : Fin n) : V.polynomial_growth_holomorphic fun x => U.p x j := by
  have := h.2.2.2.1 _ (mvpoly_eval_preserves_differentiability (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem pull_composition_iff (sh : covering_basic_properties) (co : dual_map_properties) (hU : U.valid_branch_chart) (h : U.graded_automorphism V J) (hπ : U.degree_d_covering π d)
    (f : X' → ℂ) : ((step_indicator_diff_orthogonal_pair_lattice_steps U V).pull π).holomorphic_on_chart f ↔ (V.pull π).holomorphic_on_chart f := by
  have hV := U_V_relation_preserves_pi_bound h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (refinement_domain_subset h)
  constructor
  · intro hf
    have hl : is_local_section (step_indicator_diff_orthogonal_pair_lattice_steps (U.pull π) (V.pull π)) := by
      refine is_local_section_restrict sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (refinement_open_in_parent sh hU h hz)
    exact transfer_differentiability hl rfl (fun j => pullback_preserves_smooth hc (U_V_relation_preserves_p_bound h j).1) hf
  · intro hf
    exact transfer_differentiability (is_local_section_of_valid sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => pullback_preserves_smooth (W := step_indicator_diff_orthogonal_pair_lattice_steps U V) hc (refinement_coordinate_smooth h j)) hf

theorem pull_preserves_bounded (sh : covering_basic_properties) (co : dual_map_properties) (hU : U.valid_branch_chart) (h : U.graded_automorphism V J) (hπ : U.degree_d_covering π d)
    {f : X' → ℂ} (hf : (U.pull π).polynomial_growth_holomorphic f) : (V.pull π).polynomial_growth_holomorphic f := by
  have hV := U_V_relation_preserves_pi_bound h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (refinement_domain_subset h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine restriction_preserves_smoothness hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (U_V_relation_preserves_p_bound h j))
    (hm _ (h.2.2.2.1 _ (regular_inverse_nonvanishing hU.2.1))) hf ((pull_composition_iff sh co hU h hπ f).1 ?_)
  exact restrict_preserves_smooth hs hf.1

end preconnectedness_and_covering_pullback

theorem instance_covering_map_analytic_foundations : modular_axioms_implies_refinement_preserves_pullback := by
  intro _ root_in_subfield sh co _ n X _ U V J hU h
  have hd := refinement_domain_in_closure sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨preconnectedness_and_covering_pullback.U_V_relation_preserves_pi_bound h hπ,
    preconnectedness_and_covering_pullback.covering_map_preimage_closure_preconnectedness_and_covering_pullback hπ.1 hd, preconnectedness_and_covering_pullback.pull_composition_iff sh co hU.1 h hπ,
    fun _ hf => preconnectedness_and_covering_pullback.pull_preserves_bounded sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, sym_implies, -⟩ := h.2.2.1
  rw [sym_implies] at hx ⊢
  exact preconnectedness_and_covering_pullback.nonvanishing_set_preconnected_preconnectedness_and_covering_pullback root_in_subfield sh hU hg.1 ⟨x, hx⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
