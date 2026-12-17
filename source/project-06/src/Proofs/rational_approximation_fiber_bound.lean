module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def rational_approximation_with_rational_weights : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (c₀ : V) (c : ℕ → V)
    (w : ℕ → ℝ), (∀ i, 0 < w i) →
    (∀ f : Module.Dual ℚ V, HasSum (fun i => w i * (f (c i) : ℝ)) (-(f c₀ : ℝ))) →
    ∀ m₁ k : ℕ, 0 < k → ∃ m₀ ≥ m₁, k ∣ m₀ + 1 ∧ ∃ w' : ℕ → ℚ,
      (∀ i ≤ m₀, 9999 / 10000 * w i ≤ w' i ∧ (w' i : ℝ) ≤ 10001 / 10000 * w i) ∧
      c₀ + ∑ i ∈ Finset.range (m₀ + 1), w' i • c i = 0

def sl2_linear_form_fiber_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (f : Matrix (Fin 2) (Fin 2) F →ₗ[F] F),
    f ≠ 0 → ∀ t : F,
    (Finset.univ.filter fun g : Matrix.SpecialLinearGroup (Fin 2) F =>
      f (g : Matrix (Fin 2) (Fin 2) F) = t).card ≤ 2 * Fintype.card F ^ 2

def sigma_log_exp_sum_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ M : ℕ, ∑ m ∈ Finset.range M, (ArithmeticFunction.sigma 1 m : ℝ) *
    Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤ 20 * b ^ 2 * Real.log (2 * b)

end valuation_height_bounds_3
