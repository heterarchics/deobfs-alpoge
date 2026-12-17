module
public import Proofs.digit_approximation
public import Proofs.binomial_approximation_data
public import Proofs.convolution_shift_compat
public import Proofs.onepoint_weighted_sum_bounds
public import Proofs.bilinear_form_log_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime]

theorem integral_identity_additive_combinatorics_sieve (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * upper_bound_function_additive_combinatorics_sieve k f μ ∂inverse_measure_on_Ico p) -
        (k : ℝ) ^ 2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p + ∫ μ, ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ) :=
  truncation_partition_and_conditional_expectation.conditional_expectation_integral_identity k hf

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

theorem distance_bound_additive_combinatorics_sieve_2 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_f_vanishes : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂))
    (s : ℤ) :
    dist (one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) (fun v => D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  truncation_partition_and_conditional_expectation.dist_bound_log_p D hk hkp hf hfμ hhi h_f_vanishes he s

omit [W.IsDense] in
theorem h_evaluation {k : ℕ} (hkp : k ≤ p) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure W.M k)
    (hg : ∀ v, E.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1) = one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) E.z s :=
  (weighted_sum_equals_height p (symmetry_extension.fin_to_rat_injective (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p hkp) W.mass E
    (fun v => (hg v).trans (symmetry_extension.matrix_to_one_point_identity (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) v)) s).symm

omit [W.IsDense] in
theorem distance_bound_additive_combinatorics_sieve_3 (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure W.M k)
    (hg : ∀ v, E.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), 1)) (c.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) x s)) ≤
      ∑ v, dist (E.z v) (c.core_morphism_map (x v)) := by
  have hc := symmetry_extension.fin_to_rat_injective (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p hkp
  have h : c.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) x s) = one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) (fun v => c.core_morphism_map (x v)) s :=
    (sum_commutes_with_module_hom p hc c.φ (c.is_pow_of_succ Unit) x s).symm
  rw [h_evaluation hkp E hg s, h]
  exact lipschitz_bound_probabilistic_independence_bounds p hc _ _ s

end additive_combinatorics_sieve
