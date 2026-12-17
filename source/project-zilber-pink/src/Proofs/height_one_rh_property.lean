import Mathlib
import Proofs.hecke_character_lseries

namespace invariant_function_structure

section Primes

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def height_one_spectrum_counting {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℕ :=
  {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.ncard

def arith_frob_set {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
    Q.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q}

end

end Primes

section Line

open NumberField NumberField.InfinitePlace IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

noncomputable section

open scoped Classical in
def HeckeCharacter.has_analytic_continuation_to_critical_strip {K : Type*} [Field K] [NumberField K] (c : HeckeCharacter K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.is_trivial then s - 1 else 1) * c.LSeries_2 s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def universal_rh_like_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K), c.has_analytic_continuation_to_critical_strip

end

end Line

end invariant_function_structure
