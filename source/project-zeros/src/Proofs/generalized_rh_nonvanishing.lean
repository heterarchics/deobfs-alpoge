module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace additive_combinatorics_sieve

open NumberField

def generalized_rh_half_plane_nonvanishing (K : Type*) [Field K] [NumberField K] (σ₀ : ℝ) : Prop :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

def generalized_rh_at_half : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], generalized_rh_half_plane_nonvanishing K (1 / 2)

end additive_combinatorics_sieve
