module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

namespace additive_combinatorics_sieve

def generalized_riemann_hypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    χ.LFunction s ≠ 0

def dirichlet_generalized_rh : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

end additive_combinatorics_sieve
