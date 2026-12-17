module
public import Proofs.transcendence_weight_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Height Module

def height_bound_conjecture_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (ι : Type) [Fintype ι] (y : ι → L) (a : L) (N : ℕ) (b : ℝ),
    y ≠ 0 → a ≠ 0 → 0 < N → 0 < b →
    (∀ w : HeightOneSpectrum (𝓞 L),
      ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.global_height_at_place w) →
    (∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s)) →
    m.adjusted_height ≤
      ((2 * logHeight y + finrank ℚ L * (Real.log N - Real.log b) : ℝ) : EReal)

def local_height_lower_bound_via_extension : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℝ),
    (∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L K']
      [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
        (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → compatible_valuations w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        ∀ t ∈ m.height_value_set w w' O, ℓ ≤ t) →
    (ℓ : EReal) ≤ m.global_height_at_place w

def height_compatibility_under_extension_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℝ)
    (L' L'' : Type) [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L L']
    [Algebra L L''] [Algebra L' L''] [IsScalarTower L L' L'']
    (K' K'' : Type) [Field K'] [Field K''] [Algebra L' K'] [Algebra K K'] [Algebra L'' K'']
    [Algebra K K''] [Algebra K' K''] [Algebra L' K''] [IsScalarTower L' L'' K'']
    [IsScalarTower L' K' K''] [IsScalarTower K K' K'']
    (w' : HeightOneSpectrum (𝓞 L')) (w'' : HeightOneSpectrum (𝓞 L'')) (h_val_subring_2 : ValuationSubring K''),
    compatible_valuations w' w'' →
    (∀ c : L'', algebraMap L'' K'' c ∈ h_val_subring_2 ↔ w''.valuation L'' c ≤ 1) →
    (∀ t ∈ m.height_value_set w w'' h_val_subring_2, ℓ ≤ t) →
    (∀ c : L', algebraMap L' K' c ∈ h_val_subring_2.comap (algebraMap K' K'') ↔ w'.valuation L' c ≤ 1) ∧
      (∀ t ∈ m.height_value_set w w' (h_val_subring_2.comap (algebraMap K' K'')), ℓ ≤ t)

end bounded_height_framework_2.gaussian_theta_transformations
