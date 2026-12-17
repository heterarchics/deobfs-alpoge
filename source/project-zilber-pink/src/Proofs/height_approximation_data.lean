module
public import Proofs.truncated_integral_definitions
public import Proofs.cone_existence_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D)

structure height_approximation_data (n : ℕ) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : linear_recurrence_and_polynomial_bounds p W.M
  property_2 : η.martingale_integrable
  stabilizer_fixed_point_2 : ∀ s : OnePoint (positive_valuation_set p), stabilizer_of_coloring (pair_height_add E₁ E₂) (η.box_sum_over_finite_set s)
  h_support_dist : ∀ s : OnePoint (ZMod p), dist (η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s)) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n A C E₁ E₂ s) ≤ ε
  valuation_coeff_decomp : ∀ (a c : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → ∀ (v : OnePoint (ZMod p)) (L L' : saturation_set → ZMod (p ^ n)),
    cone_relation E₁ E₂ v L L' →
    inner_product_of_Z_up p n (a + c) C + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
        δ * (√(inner_product_of_Z_up p n a a) + √(inner_product_of_Z_up p n c c)) ≤
      fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n c L')) η
  pos : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) η
  neg : ∀ B : partition_block, -lift_sum_formula p n A - lift_sum_formula p n C - δ ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (B.neg_2 W)) η
  digit_weighted_bound : η.digit_weighted_with_piecewise_gamma ≤ ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p

structure height_pair_approximation_data (n : ℕ) (convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : height_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg (pS t lam e om n) (q_sequence t lam e om n) ε₁ δ
  b : height_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg (composition_measurable_bounded_integrals t lam e om) (base_error_term e om) ε₁ δ
  zero_t : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : saturation_set → ZMod (p ^ n), cone_relation convolution_arg_2 convolution_arg s L L' →
    t * main_expression p t lam e om n (inverse_matrix_is_positive t lam e om n) (recurrence_seq t lam e om n) - t * ε₁ ≤
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration {proportional_entries_from (K := positive_valuation_set p) p s}
        (fun _ => t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L')) β.η
  disjoint_card_cond : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → saturation_set → ZMod (p ^ n), (∀ v ∈ N, cone_relation convolution_arg_2 convolution_arg v (L v) (L' v)) →
    lam * (inner_product_of_Z_up p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) (pS t lam e om n) +
        inner_product_of_Z_up p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (q_sequence t lam e om n) - ε₁) ≤
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p))
        (fun v => t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
          mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (sequence_x t lam e om n) (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))) β.η
  h_disjoint_card_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → saturation_set → ZMod (p ^ n), (∀ v ∈ N, cone_relation convolution_arg_2 convolution_arg v (L v) (L' v)) →
    lam * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om) +
        langlands_T_sequence_bounds.coefficient_true_branch e * (lift_sum_formula p n (composition_measurable_bounded_integrals t lam e om) + lift_sum_formula p n (base_error_term e om)) - ε₁) ≤
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p))
        (fun v => t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) ⊞₂
          mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))) b.η

end additive_combinatorics_sieve
