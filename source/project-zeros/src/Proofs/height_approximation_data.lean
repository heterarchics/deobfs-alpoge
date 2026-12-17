module
public import Proofs.scaled_error_bound_truncation
public import Proofs.cone_existence_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (good_points_density : zeta_measure_structure D)

structure height_approximation_data (n : ℕ) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : linear_recurrence_and_polynomial_bounds p W.M
  property_2 : η.martingale_integrable
  stabilizer_fixed_point_5 : ∀ s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), stabilizer_of_coloring (shifted_pair E₁ E₂) (η.support_pair s)
  h_support_dist : ∀ s : OnePoint (ZMod p), dist (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) (cone_construction_cone_evaluation_decomposition_2 good_points_density n A C E₁ E₂ s) ≤ ε
  valuation_coeff_decomp : ∀ (a c : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → ∀ (v : OnePoint (ZMod p)) (L L' : product_finite_type → ZMod (p ^ n)),
    cone_relation E₁ E₂ v L L' →
    cross_sum_p_adic p n (a + c) C + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m ⊓ c m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) -
        δ * (√(cross_sum_p_adic p n a a) + √(cross_sum_p_adic p n c c)) ≤
      inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (mollifier_function_construction good_points_density n a L ⊞₂ mollifier_function_construction good_points_density n c L')) η
  pos : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η
  neg : ∀ B : partition_block, -top_val p n A - top_val p n C - δ ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) η
  digit_weighted_bound : η.sup_value ≤ ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p

structure height_pair_approximation_data (n : ℕ) (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : height_approximation_data good_points_density n convolution_arg_2 convolution_arg (pS t lam e om n) (q_sequence t lam e om n) ε₁ δ
  b : height_approximation_data good_points_density n convolution_arg_2 convolution_arg (composition_measurable_bounded_integrals t lam e om) (base_error_term e om) ε₁ δ
  upper_set : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : product_finite_type → ZMod (p ^ n), cone_relation convolution_arg_2 convolution_arg s L L' →
    t * main_expression p t lam e om n (truncated_measurable_bounded_integrals t lam e om n) (truncated_c_prime t lam e om n) - t * ε₁ ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation {onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s}
        (fun _ => t.toNNReal • (mollifier_function_construction good_points_density n (truncated_measurable_bounded_integrals t lam e om n) L ⊞₂ mollifier_function_construction good_points_density n (truncated_c_prime t lam e om n) L')) β.η
  disjoint_card_cond : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → product_finite_type → ZMod (p ^ n), (∀ v ∈ N, cone_relation convolution_arg_2 convolution_arg v (L v) (L' v)) →
    lam * (cross_sum_p_adic p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) (pS t lam e om n) +
        cross_sum_p_adic p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (q_sequence t lam e om n) - ε₁) ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
        (fun v => t.toNNReal • (mollifier_function_construction good_points_density n (w_sequence t lam e om n) (L (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) ⊞₂
          mollifier_function_construction good_points_density n (sequence_x t lam e om n) (L' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))) β.η
  h_disjoint_card_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → product_finite_type → ZMod (p ^ n), (∀ v ∈ N, cone_relation convolution_arg_2 convolution_arg v (L v) (L' v)) →
    lam * (cross_sum_p_adic p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + cross_sum_p_adic p n (base_error_term e om) (base_error_term e om) +
        langlands_T_sequence_bounds.sigma_r_V e * (top_val p n (composition_measurable_bounded_integrals t lam e om) + top_val p n (base_error_term e om)) - ε₁) ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
        (fun v => t.toNNReal • (mollifier_function_construction good_points_density n (om_plus_one_truncated om n) (L (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) ⊞₂
          mollifier_function_construction good_points_density n om (L' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))) b.η

end additive_combinatorics_sieve
