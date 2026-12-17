module
public import Proofs.cubic_fourier_moments
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
open MeasureTheory bounded_height_framework.V.algebraic_independence_bounding

def fourth_moment_bound_cubic_moment_bounds (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ (a b : ℤ) (T : Finset (Fin 4 → ℤ)),
  (∀ x ∈ T, (∀ i, (N : ℤ) ≤ x i ∧ x i ≤ 2 * N) ∧ ∑ i, x i = a ∧ ∑ i, x i ^ 3 = b) →
    (T.card : ℝ) ≤ K n * (N : ℝ) ^ (1 / (n + 1) : ℝ)

def exponential_sum_eighth_moment (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ a : ℤ → ℂ,
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 ≤
      K n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2) ^ 4

def ceil_inverse_bound_2 : Prop := ∀ K : ℕ → ℕ, fourth_moment_bound_cubic_moment_bounds K → cubic_count_subpolynomial fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def torus_integration : Prop := ∀ (N : ℕ) (a : ℤ → ℂ),
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 =
      ∫ t, ‖fourier_sum_cubic (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8

def lift_growth_iteration : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ,
  (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) ≤ G' n

def ceil_simplification : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → fourth_moment_bound_cubic_moment_bounds G → exponential_sum_eighth_moment G'

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
