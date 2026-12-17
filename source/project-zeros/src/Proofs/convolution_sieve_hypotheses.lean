module
public import Proofs.convolution_entropy_bound
public import Proofs.injective_classification_weighted
public import Proofs.zmod_fiber_density
public import Proofs.entropy_sparse_bound
public import Proofs.additive_sieve_main
public import Proofs.additive_combinatorics_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

open Classical in
def image_of_integer_map (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (indexing_map_density_and_fiber_bounds.sigma_reindexed_sum p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))

def complement_set_one_point (p H' k : ℕ) [Fact p.Prime] : Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
  {s | ∃ c : ZMod p, s = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (c : OnePoint (ZMod p)) ∧ c ∉ indexing_map_density_and_fiber_bounds.sigma_reindexed_sum p H' k ∧ c ≠ 0}

def character_evaluation_onepoint (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup equiv_relabeling_as_monodromy_matrix) (x : (Bool × Fin H') × G) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (((indexing_map_density_and_fiber_bounds.slope_at_prime Y H' x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def convolution_of_two_measures (good_points_density : zeta_measure_structure D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) : W.M.F :=
  mollifier_function_construction good_points_density n om convolution_arg_2 ⊞₂ mollifier_function_construction good_points_density n om convolution_arg

def combined_measure_element (good_points_density : zeta_measure_structure D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) (t e : ℝ) (Y N' H' : ℕ)
    (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (G : Subgroup equiv_relabeling_as_monodromy_matrix) (x : (Bool × Fin H') × G) : W.M.F :=
  t.toNNReal • ((convolution_of_two_measures good_points_density n om convolution_arg_2 convolution_arg ⊞₂ kernel_quotient_path_construction W (combined_modular_function_with_weight Y N' (indexing_map_density_and_fiber_bounds.slope_at_prime Y H' x.1))) ⊞₂
    (1 / 2 + e.toNNReal) • ((x.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))

def error_term_with_inverse_point (good_points_density : zeta_measure_structure D) (n : ℕ) (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : linear_recurrence_and_polynomial_bounds p W.M)
    (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : linear_recurrence_and_polynomial_bounds p W.M) : ℝ :=
  martingale_type_via_monotone_linear_growth.lipschitz_extension s (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 good_points_density n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg
    (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) s)) w - t * inner_product_form β w

structure sieve_hypotheses_structure (good_points_density : zeta_measure_structure D) (n : ℕ) (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (G : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η h_complexity_nn ζ : ℝ) where
  hw : prime_interval_and_condition_prop
  hyps : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om
  unit_interval_measure : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)
  T : height_pair_approximation_data good_points_density n convolution_arg_2 convolution_arg t lam e k om (image_of_integer_map p H' k) ε₁ δ'
  h_delta_prime_bound : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  h_norm_bound_21 : norm_from_origin (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) + 1 ≤ M
  h_norm_bound_10 : ∀ v : ℤ, norm_from_origin (kernel_quotient_path_construction W (combined_modular_function_with_weight Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : diophantine_approximation_condition_additive_combinatorics_sieve good_points_density n I₀ ![convolution_arg_2, convolution_arg] h_complexity_nn (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ (combined_modular_function_with_weight Y N' v) (combined_modular_function_with_weight Y N' (v + p)) η)
  y_le_p : Y ≤ p
  p_minus_y_bound : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  sieve_size_bound : 4 * H' + k ≤ p
  k_at_least_three : 3 ≤ k
  theorem_implies : k * t ≤ p
  hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀
  hpr : ∀ s : ZMod p, dist (Lift.proj_fixed_points G (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (cone_construction_cone_evaluation_decomposition_2 good_points_density n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W I₀))
    (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (cone_construction_cone_evaluation_decomposition_2 good_points_density n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W I₀)) ≤ h_complexity_nn
  hη : 0 ≤ η
  h_nonneg_36 : 0 ≤ h_complexity_nn
  sieve_error_bound_3 : h_complexity_nn + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  h_delta_nonneg_3 : 0 ≤ δ
  delta_nonneg : 0 ≤ δ'
  zeta_nonneg : 0 ≤ ζ
  height_pos_x : 0 < H'

end additive_combinatorics_sieve
