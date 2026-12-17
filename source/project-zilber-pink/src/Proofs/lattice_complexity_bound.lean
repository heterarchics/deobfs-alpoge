import Proofs.sieve_approximation_defs
import Proofs.vandermonde_determinant_bound
import Proofs.sieve_prime_weights

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ]

structure theta_structure_torus_fourier_theta_series (Z : σ → integer_valued_function) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ) (π' : ℝ) where
  g : Fin k → exists_renaming_subgroup
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, bounded_prime_predicate (transformed_process (g v) Z) (unit_from_truncation Z α γ 1 (N v)) π'
  E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k
  parameterized_level_map : ∀ v, E.parameterized_level_map v = shear_update_and_product_bounds.negated_fin_embedding (N v)
  scaled_ker_projection : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace theta_structure_torus_fourier_theta_series
variable {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π')
def box_sum_over_finite_set (s : ℤ × ℤ) : A.M.F := F.E.box_sum_over_finite_set (imag_det_def s)
def base_change_data (_F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop := IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def step_integral (_F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end theta_structure_torus_fourier_theta_series
end bounded_height_framework.E.implication_chain_framework
