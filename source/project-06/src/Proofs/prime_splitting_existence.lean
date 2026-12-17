module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def hermite_bound_sqrt (D : ℕ) : ℝ :=
  Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) ^ 2)

noncomputable def bound_exponential (d : ℕ) (S₀ B : ℝ) : ℕ :=
  (3 * ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊) ^ d

def prime_splitting_existence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset ℕ) (S₀ : ℝ), (∀ l ∈ S, l.Prime) → 1 ≤ S₀ →
    ∑ l ∈ S, Real.log l ≤ S₀ →
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧
      l ≤ bound_exponential (finrank ℚ K)
        (S₀ + finrank ℚ K ^ 2 * Real.log (2 * hermite_bound_sqrt (discr K).natAbs))
        (hermite_bound_sqrt (discr K).natAbs) ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l

end valuation_height_bounds_3
