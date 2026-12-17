module

public import Proofs.p_adic_cone_construction
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.inner_product_normed_cone
import Proofs.inner_product_norm_ineq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem cone_approximation_squared_distance_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b α))
    {K : ℝ≥0} (h_derivative_bound_2 : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, b α i μ ≤ K) {h : (product_finite_type → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : approx_pair_shift_probabilistic_independence_bounds_2 δ (additive_combinatorics_sieve.Cone.cone_module_from_family S n b) h) (hl₂ : approx_pair_shift_probabilistic_independence_bounds_2 δ h fun E => K • kernel_quotient_path_construction W E)
    (h₀ : ∀ E : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (h E)) ≤ δ)
    {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) (h E) ^ 2 ≤
      K * (inner_product_form (h E) (kernel_quotient_path_construction W E) - inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) (kernel_quotient_path_construction W E)) +
        10 * δ * (K * norm_from_origin (kernel_quotient_path_construction W E) + norm_from_origin (h E) + norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) + δ) := by
  have hfix : stabilizer_of_coloring E (h E) := fun g hg => by rw [hh g E hE, hg]
  have h_last_component_15 : norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) ^ 2 - δ * norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) ≤
      inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) (h E) :=
    quadratic_bound_via_local_section (additive_combinatorics_sieve.Cone.transform_preserves_validity S hb) (additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S hb fun α μ hμ => h_derivative_bound_2 α 0 μ hμ) hE.1
      (f := id) hE hfix ((delta_approx_iff_pointwise.mp hl₁) E hE)
  have hUp := inner_product_norm_inequalities.main_variance_bound_inner_product_norm_inequalities S hW hb h_derivative_bound_2 hh hδ hl₁ hl₂ h₀ hE
  have h1 := norm_nonneg_normed_cone_structure_3 (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E)
  have h2 := norm_nonneg_normed_cone_structure_3 (h E)
  have h3 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end spectral_character_approximation.truncation_cone_approximation
