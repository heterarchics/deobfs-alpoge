import Proofs.valuation_dichotomy_height
import Proofs.second_deriv_analysis

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace derivation_frame_existence

theorem log_weight_lipschitz_from_second_derivative : bounded_height_framework_2.main_multivariable_approximation.second_derivative_axioms → analytic_log_convexity_condition := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o phi_is_analytic component_2 base_exp_two_b_pow_b h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (phi_is_analytic a y m).continuousAt
  have bound_card_product_function_space : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((component_2 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (bound_card_product_function_space y m).continuousWithinAt,
    fun y m => ⟨_, (bound_card_product_function_space y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, matrix_divisibility_implies_subspace_preservation⟩ := second_derivative_analysis.matrix_det_norm_lower_bound (base_exp_two_b_pow_b.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have four_element_fin_vector : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, poly_f, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (matrix_divisibility_implies_subspace_preservation.and four_element_fin_vector))
  refine ⟨r, poly_f, c', c1, fun z hz ψ hψ max_valuation M hM => ?_⟩
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    second_derivative_analysis.shift_deriv (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (phi_is_analytic a z main_theorem_chain_2_main_implication_chains) ((h z main_theorem_chain_2_main_implication_chains).2.2 a) (M j)
  exact second_derivative_analysis.sup_2 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (component_2 z main_theorem_chain_2_main_implication_chains) (h z main_theorem_chain_2_main_implication_chains).1 a1 a2 a3 max_valuation

end derivation_frame_existence
