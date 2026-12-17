module
public import Proofs.vojta_integral_functional
import Proofs.step_function_discretization
import Proofs.ultrafilter_limit_coupling
import Proofs.sup_convolution_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace approximate_point_existence_2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem approximate_point_existence {y : h.W.M.F} {R R' δ : ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant} (hδ : 0 < δ) (hy : h.finite_step_range_condition y)
    (hR : step_function_threshold_probabilistic_independence_bounds y R) (hR' : R + 2 * δ ≤ R') (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    ∃ w : h.W.M.F, h.finite_step_range_condition w ∧ step_function_is_staircase w δ R' ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I w ∧ h.conductor_sum w ≤ h.conductor_sum y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.exists_depth_n_exact_extension hy hδ
  have hm : lift_sum_formula (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  have hW : y.bounded_support_step R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := step_function_structure_entropy_decomposition_determinant.step_property_shifted_by_theta hδ hW hθ
  have hfin : h.finite_step_range_condition ((y.quantize_step δ θ hδ).translate_step (-θ)) := by
    simpa using h.smul_trunc_preserves_validity 1 (-θ) (h.admissible_under_perturbation hδ hy)
  refine ⟨(y.quantize_step δ θ hδ).translate_step (-θ), hfin, hM.monotone_in_R_step_function_discretization hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.smul_eq_smul_def] at e ⊢
    rw [h.W.commutes_with_group_action]
    congr 1
    ext1
    funext a
    rw [h.W.step_commutes_with_group_action_admissible_group_action, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, ← h.W.step_commutes_with_group_action_admissible_group_action, e]
  · have e := h.measure_scales_under_smul 1 (-θ) (y.quantize_step δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := ultrafilter_limit_structure.lipschitz_bound_on_translation (y.quantize_step δ θ hδ) (-θ) 0
    have d2 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta hδ y (θ := θ)
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.quantize_step δ θ hδ).translate_step (-θ)) (y.quantize_step δ θ hδ) y
    rw [dist_comm (y.quantize_step δ θ hδ) y] at this
    have h_theta_4 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end approximate_point_existence_2

end additive_combinatorics_sieve.Field
