module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

def transcendence_basis_valuation_bound_valuation_height_one_bounds_3 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (x : Fin g → K), IsTranscendenceBasis L x →
  is_adic_ring_condition L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → ∃ T : Fin g → K, smooth_frame_structure w O T

def valuation_subring_fractional_approximation_valuation_height_one_bounds_3 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K), is_adic_ring_condition L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  ∀ y : K, y ≠ 0 → ∃ c : L, c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

def height_one_summable_bound_valuation_height_one_bounds_3 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : transcendence_basis_data_gaussian_theta_transformations L K g) (ℓ : HeightOneSpectrum (𝓞 L) → ℝ), (Function.support ℓ).Finite →
  (∀ w, (ℓ w : EReal) ≤ m.global_height_at_place w) → ((∑ᶠ w, ℓ w : ℝ) : EReal) ≤ m.total_height_sum

def local_weight_for_ideal {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  (FractionalIdeal.count L' w' I : ℝ) * valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : L) /
    valuation_log_gaussian_theta_transformations w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) * Real.log (Ideal.absNorm w.asIdeal)

def ideal_norm_height_one_decomposition : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
  ∃ if_then_pick : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L'), (∀ w, compatible_valuations w (if_then_pick w)) ∧
    (Function.support fun w => local_weight_for_ideal w (if_then_pick w) I).Finite ∧
    (finrank ℚ L : ℝ) / finrank ℚ L' * Real.log (FractionalIdeal.absNorm I) ≤ ∑ᶠ w, local_weight_for_ideal w (if_then_pick w) I

def transcendence_basis_lift : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (g : ℕ) (x : Fin g → K),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) → IsTranscendenceBasis L x →
  ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L₁ K₁) (_ : Algebra K K₁),
    commuting_square_compatible (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) ∧
    IsTranscendenceBasis L₁ (algebraMap K K₁ ∘ x)

def height_one_compatibility_tower : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ K₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁] [Algebra L₁ K₁] [Algebra K K₁]
  (L₃ K₃ : Type) [Field L₃] [NumberField L₃] [Algebra L L₃] [Field K₃] [Algebra L K₃] [Algebra L₃ K₃]
  [Algebra K K₃] [IsScalarTower L L₃ K₃] [IsScalarTower L K K₃]
  (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₃ : HeightOneSpectrum (𝓞 L₃)),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) →
  commuting_square_compatible (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) →
  Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K₃)
    (IsScalarTower.toAlgHom L L₃ K₃)) →
  IntermediateField.adjoin L₃ (Set.range (algebraMap K K₃)) = ⊤ →
  compatible_valuations w w₁ → compatible_valuations w w₃ →
  ∃ (L₄ field_data_2 : Type) (_ : Field L₄) (_ : NumberField L₄) (_ : Field field_data_2)
    (_ : Algebra L L₄) (_ : Algebra L₁ L₄) (_ : Algebra L₃ L₄)
    (_ : Algebra L₄ field_data_2) (_ : Algebra K field_data_2) (_ : Algebra K₁ field_data_2) (_ : Algebra K₃ field_data_2) (_ : Algebra L₁ field_data_2)
    (_ : Algebra L₃ field_data_2)
    (_ : IsScalarTower L L₁ L₄) (_ : IsScalarTower L L₃ L₄)
    (_ : IsScalarTower L₁ L₄ field_data_2) (_ : IsScalarTower L₁ K₁ field_data_2) (_ : IsScalarTower K K₁ field_data_2)
    (_ : IsScalarTower L₃ L₄ field_data_2) (_ : IsScalarTower L₃ K₃ field_data_2) (_ : IsScalarTower K K₃ field_data_2)
    (w₄ : HeightOneSpectrum (𝓞 L₄)),
    compatible_valuations w₁ w₄ ∧ compatible_valuations w₃ w₄ ∧
    commuting_square_compatible (algebraMap L L₄) (algebraMap L K) (algebraMap L₄ field_data_2) (algebraMap K field_data_2) ∧
    commuting_square_compatible (algebraMap L₁ L₄) (algebraMap L₁ K₁) (algebraMap L₄ field_data_2) (algebraMap K₁ field_data_2)

def differential_form_valuation_count_bound : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (ω : ⋀[K]^g Ω[K⁄L]) (I : FractionalIdeal (𝓞 L)⁰ L), I ≠ 0 → (I : Set L) = integral_form_conductor_set L (𝓞 L) ω →
  ∀ w : HeightOneSpectrum (𝓞 L), ∃ O : Subalgebra (𝓞 L) K, is_adic_ring_condition L O ∧
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) ∧
    ∀ c : L, c ≠ 0 → differential_form_generated_by L O (algebraMap L K c • ω) → FractionalIdeal.count L w I ≤ valuation_log_gaussian_theta_transformations w c

def kaehler_differential_exterior_power_span_valuation_height_one_bounds_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ)
  (O : ValuationSubring K) (T : Fin g → K),
  (∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) →
  (∀ y : K, y ≠ 0 → ∃ c : L, algebraMap L K c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O) →
  ∀ (c : K) (ω : ⋀[K]^g Ω[K⁄L]), kaehler_form_in_subring O c ω →
    ∃ a ∈ O, ω = c • a • exteriorPower.ιMulti K g (fun i => KaehlerDifferential.D L K (T i))

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
