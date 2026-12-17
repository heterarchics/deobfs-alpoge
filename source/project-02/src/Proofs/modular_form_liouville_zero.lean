import Proofs.zero_set_measure_zero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem modular_form_axioms_imply_liouville_zero_set : main_theorem_combined_covering_map_analytic_foundations := by
  intro k rem n O h hO hc hh ⟨poly_family, h_aeval_eq_8, kernel_nonzero⟩
  have delta_neighborhood : ∀ ξ ∈ O, ∃ᶠ z in 𝓝 ξ, h z ≠ 0 := fun ξ hξ homogeneous_form_eval_diophantine_approximation_main_2 =>
    kernel_nonzero ((k.complex_analytic_subalgebra_discriminant_fiber_algebra n O hO).1 h hh |>.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hξ
      (homogeneous_form_eval_diophantine_approximation_main_2.mono fun z hz => not_not.1 hz) h_aeval_eq_8)
  have h_second_component_17 : O ⊆ closure {ξ ∈ O | h ξ ≠ 0} := fun ξ hξ =>
    mem_closure_iff_frequently.2 (((delta_neighborhood ξ hξ).and_eventually (hO.mem_nhds hξ)).mono fun z hz => ⟨hz.2, hz.1⟩)
  refine ⟨h_second_component_17, zero_set_measure_zero.zero_set_measure_zero_open hO hh delta_neighborhood, isPreconnected_of_forall_constant ?_⟩
  intro u hu x hx y hy
  have hS : IsOpen {ξ ∈ O | h ξ ≠ 0} := hh.continuousOn.isOpen_inter_preimage hO isOpen_ne
  let c : Bool → ℂ := fun b => cond b 1 0
  have c_injective : Function.Injective c := by
    rintro (_ | _) (_ | _) <;> simp [c]
  have hf : DifferentiableOn ℂ (c ∘ u) {ξ ∈ O | h ξ ≠ 0} := by
    intro z hz
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 z, u w = u z :=
      (hu.continuousAt (hS.mem_nhds hz)).eventually (p := fun b => b = u z) (by simp [nhds_discrete])
    exact ((differentiableAt_const (c (u z))).congr_of_eventuallyEq
      (homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => congrArg c hw)).differentiableWithinAt
  obtain ⟨g, hg, hgf⟩ := rem n O h (c ∘ u) hO hh h_second_component_17 hf fun ξ _ => ⟨1, one_pos, by
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun z => ?_) ?_
    · cases hz : u z <;> simp [c, hz]
    · rw [setLIntegral_one]
      exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  have hfin : (range c).Finite := finite_range c
  have hmaps : MapsTo g O (range c) := fun z hz => by
    have := ((hg.continuousOn z hz).mono (sep_subset _ _)).mem_closure_image (h_second_component_17 hz)
    refine hfin.isClosed.closure_subset (closure_mono ?_ this)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨u w, (hgf hw).symm⟩
  have := hc.constant_of_mapsTo hfin.isDiscrete hg.continuousOn hmaps hx.1 hy.1
  rw [hgf hx, hgf hy] at this
  exact c_injective this

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
