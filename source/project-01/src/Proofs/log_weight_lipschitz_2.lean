import Proofs.bounded_height_framework_2
import Proofs.second_deriv_analysis

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems

theorem log_weight_lipschitz_from_second_derivative : second_derivative_axioms → analytic_log_convexity_condition := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o phi_is_analytic component_2 h
  obtain ⟨power_of_two_bound_approximation_framework, hP⟩ := hW.2 U Φ V o phi_is_analytic fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have bound_card_product_function_space : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((power_of_two_bound_approximation_framework.continuousAt (o.mem_nhds m)).mul ((component_2 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (bound_card_product_function_space y m).continuousWithinAt,
    fun y m => ⟨_, (bound_card_product_function_space y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, matrix_divisibility_implies_subspace_preservation⟩ := derivation_frame_existence.second_derivative_analysis.matrix_det_norm_lower_bound (V := fun _ : complex_vector_main_multivariable_approximation p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, poly_f, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (matrix_divisibility_implies_subspace_preservation.and (o.mem_nhds m)))
  refine ⟨r, poly_f, c', c1, fun z hz ψ hψ max_valuation M hM => ?_⟩
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact derivation_frame_existence.second_derivative_analysis.sup_2 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (component_2 z main_theorem_chain_2_main_implication_chains) (h z main_theorem_chain_2_main_implication_chains).1 a1 a2 a3 max_valuation

end ideal_saturation_main_theorems
