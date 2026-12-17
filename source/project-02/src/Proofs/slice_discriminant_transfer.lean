import Proofs.slice_discriminant_nonzero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace slice_discriminant_transfer

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X (n + 1)} {a : lifting_data_valuation_ring_axioms (n + 1)}

theorem slice_preserves_property_slice_discriminant_transfer_2 (sh : covering_basic_properties) (hU : U.valid_branch_chart) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.monodromy_around_circle f) :
    (U.slice a).monodromy_around_circle f := by
  refine ((sh n X _ (slice_property_from_discriminant sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (slice_domain_characterization U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := local_section_through_point sh hU hxU
  refine ⟨_, _, slice_preserves_covering_map_analytic_foundations U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (cons_polynomial_eval_differentiable_first a).differentiableOn fun _ hz => hz

theorem slice_preserves_property_slice_discriminant_transfer_3 (sh : covering_basic_properties) (hU : U.valid_branch_chart) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) :
    (U.slice a).polynomial_growth_holomorphic f := by
  obtain ⟨b, C, hC, h⟩ := (analytic_on_growth_bound_eventually hf).exists
  obtain ⟨K, hK, hle⟩ := slice_norm_bounded_by_constant a
  refine analytic_on_of_growth_bound (slice_preserves_property_slice_discriminant_transfer_2 sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (slice_domain_characterization U a x).1 hx
  rw [eval_slice_delta_eq_cons_eval_delta, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (one_plus_sum_sq_norms_pos _).le

theorem slice_preserves_bound (sh : covering_basic_properties) (hU : U.valid_branch_chart) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) :
    (U.slice a).admissible_data_condition_linear_recurrence_and_polynomial_bounds B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => slice_preserves_property_slice_discriminant_transfer_3 sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem slice_alpha_le_U_alpha : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := slice_norm_bounded_by_constant a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((slice_domain_characterization U a x).1 hx).2] at this
  rw [structure_with_polynomial_data.α, structure_with_polynomial_data.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (one_plus_sum_sq_norms_pos _).ne']
  exact Real.log_le_log (one_plus_sum_sq_norms_pos _) this

omit [TopologicalSpace X] in
theorem U_alpha_le_slice_alpha : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := slice_norm_monotone a ((U.slice a).p x)
  rw [((slice_domain_characterization U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (one_plus_sum_sq_norms_pos _) (by linarith)

end slice_discriminant_transfer

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
