import Proofs.sieve_approximation_defs
import Proofs.shear_matrix_discriminant
import Proofs.divisor_sum_height_ineq

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ]

structure geometric_setup_linear_recurrence_and_polynomial_bounds (Z : σ → integer_valued_function) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ) (π' : ℝ) where
  g : Fin k → exists_renaming_subgroup
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, twisted_all_steps_in_complement (transformed_process (g v) Z) (elementary_row_equiv Z α γ 1 (N v)) π'
  E : adelic_structure.bounded_matrix_family A k
  degree_shifted_map : ∀ v, E.degree_shifted_map v = shear_update_and_product_bounds.pair_index_to_nat (N v)
  approximation_step_frobenius_approximation_convergence : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  H_eq_via_subtype : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace geometric_setup_linear_recurrence_and_polynomial_bounds
variable {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : geometric_setup_linear_recurrence_and_polynomial_bounds Z α γ y ρ k N H π')
def ef (s : ℤ × ℤ) : A.M.F := F.E.ef (int_pair_to_rat_pair s)
def valid_encoding_structure_conditional_midpoint_protocol (_F : geometric_setup_linear_recurrence_and_polynomial_bounds Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop := IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def step_integral (_F : geometric_setup_linear_recurrence_and_polynomial_bounds Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end geometric_setup_linear_recurrence_and_polynomial_bounds
end bounded_height_framework.E.implication_chain_framework
