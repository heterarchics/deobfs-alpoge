module

public import Proofs.galois_l_function_property
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace spectral_character_approximation

noncomputable section

open NumberField IsDedekindDomain

def galois_artin_representation_conjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (s₀ : ℂ), s₀ ≠ 1 →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ (L ≃ₐ[K] L) W),
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (L ≃ₐ[K] L) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
        (∀ v, local_factor_frobenius_data ρ v (P v)) → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) →
        analyticOrderAt f s₀ = Module.finrank ℂ (ρ.linHom τ).invariants) ∧
      ∀ (M : IntermediateField K L) (Z : ℂ → ℂ), Differentiable ℂ Z →
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta M s) →
        analyticOrderAt Z s₀ = Module.finrank ℂ
          (Representation.invariants (τ.comp M.fixingSubgroup.subtype))

end

end spectral_character_approximation
