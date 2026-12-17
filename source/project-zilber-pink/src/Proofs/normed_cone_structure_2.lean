module

public import Proofs.convex_geometry_busemann

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

class normed_smul_metric_space (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  dist_smul_eq_mul_dist_v2 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  dist_smul_eq : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]
def p_adic_norm_formula (x : X) : ℝ := dist x 0
def fin_sum_inclusion (x y : X) : ℝ := (p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 - dist x y ^ 2) / 2
variable [katet_metric_space X]
def box (x y : X) : X := (2 : ℝ≥0) • katet_metric_space.mid x y
scoped infixl:65 " ⊞₂ " => box
structure convex_hull_like_set (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, fin_sum_inclusion z (x ⊞₂ y) = fin_sum_inclusion z x + fin_sum_inclusion z y
def valid_params_probabilistic_independence_bounds (n n' z : X) : Prop := fin_sum_inclusion z n + fin_sum_inclusion z n' = 0
def average_in_convex_set (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => average_in_convex_set x n ⊞₂ x n
end normed_smul_metric_space

end entropy_decomposition_determinant
