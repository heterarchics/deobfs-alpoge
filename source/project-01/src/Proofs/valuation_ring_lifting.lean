module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension

open NumberField IsDedekindDomain

def perfect_field_local_artinian_is_field : Prop :=
  ∀ (k C : Type) [Field k] [PerfectField k] [CommRing C] [Algebra k C] [IsLocalRing C] [IsArtinianRing C],
    Algebra.EssFiniteType k C → Algebra.FormallySmooth k C → IsField C

def alg_ooL_K_prime_2 : Prop :=
  ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) (O : Subalgebra (𝓞 L) K),
    Algebra.FormallySmooth (𝓞 L) O → Algebra.EssFiniteType (𝓞 L) O →
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    commuting_square_compatible (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
    compatible_valuations w w' →
      Algebra.FormallySmooth (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      Algebra.EssFiniteType (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≠ ⊤

def dedekind_prime_lifting_formally_smooth_valuation_extension_2 : Prop :=
  perfect_field_local_artinian_is_field → ∀ (R F : Type) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R), Function.Injective (algebraMap R F) → Q.IsMaximal → Q ≠ ⊥ →
    Finite (R ⧸ Q) →
    Algebra.FormallySmooth R A → Algebra.EssFiniteType R A → Q.map (algebraMap R A) ≠ ⊤ →
      ∃ P : Ideal A, ∃ _ : P.IsPrime, P.comap (algebraMap R A) = Q ∧ ValuationRing (Localization.AtPrime P)

def valuation_subring_uniqueness_formally_smooth_valuation_extension : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring L),
    (∀ r : 𝓞 L, (r : L) ∈ V) → (∀ r ∈ w.asIdeal, ∀ x ∈ V, (r : L) * x ≠ 1) →
      ∀ c : L, c ∈ V ↔ w.valuation L c ≤ 1

def algebraic_independence_preserved_formally_smooth_valuation_extension : Prop :=
  ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L L'] {ι : Type} (T : ι → K),
    commuting_square_compatible (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
      AlgebraicIndependent L T → AlgebraicIndependent L' (algebraMap K K' ∘ T)

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension
