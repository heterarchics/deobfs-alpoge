module
public import Proofs.weight_function_validity
public import Proofs.orthogonal_lift_decomposition
public import Proofs.weight_defect_density
public import Proofs.cone_weighted_decomposition
public import Proofs.energy_function_continuity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem cone_height_one_integral_identity (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bdd_above_on_Ico p (d v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, measurable_bdd_above_on_Ico p γ → nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => (lipschitz_homomorphism_fiber_function.integral_step_def B (d v) v ⊞₂ lipschitz_homomorphism_fiber_function.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 :=
  cone_energy_and_norm_expansion.energy_identity_exact B N d c hd hc hy s

end additive_combinatorics_sieve.Cone
