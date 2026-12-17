module
public import Proofs.height_one_spectrum_cover

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2
open NumberField IsDedekindDomain Module

def algebraic_element_transfer_single : Prop := ∀ (L K L₂ K₂ : Type) [Field L] [CharZero L] [Field K] [Algebra L K]
  [Field L₂] [Algebra L L₂] [FiniteDimensional L L₂] [Field K₂] [Algebra L₂ K₂] (q : K →+* K₂),
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) →
  (algebraMap L₂ K₂).comp (algebraMap L L₂) = q.comp (algebraMap L K) →
  IntermediateField.adjoin L₂ (Set.range q) = ⊤ →
  ∀ x : K₂, IsAlgebraic L₂ x → x ∈ Set.range (algebraMap L₂ K₂)

def algebraic_element_transfer_compatible_compatible_valuations_height_one_3 : Prop := ∀ (L K L₃ K₃ L' K' : Type) [Field L] [CharZero L] [Field K]
  [Algebra L K] [Field L₃] [Algebra L L₃] [FiniteDimensional L L₃] [Field K₃] [Field L'] [Field K']
  (p : L₃ →+* K₃) (q : K →+* K₃) (j : L →+* L') (c : L' →+* K') (φ : K →+* K') (β : L₃ →+* L'),
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) →
  p.comp (algebraMap L L₃) = q.comp (algebraMap L K) →
  Subfield.closure (Set.range p ∪ Set.range q) = ⊤ →
  commuting_square_compatible j (algebraMap L K) c φ → β.comp (algebraMap L L₃) = j →
  (letI := β.toAlgebra; FiniteDimensional L₃ L') →
  ∃ κ : K₃ →+* K', κ.comp q = φ ∧ κ.comp p = c.comp β ∧ commuting_square_compatible β p c κ

def height_one_spectrum_factorization_compatible_valuations_height_one_3 : Prop := ∀ (L L₂ : Type) [Field L] [NumberField L] [Field L₂] [NumberField L₂]
  [Algebra L L₂] (w : HeightOneSpectrum (𝓞 L)) (w₂ : HeightOneSpectrum (𝓞 L₂)), compatible_valuations w w₂ →
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' : Type) [Field L']
    [NumberField L'] (b : L₁ →+* L') (w' : HeightOneSpectrum (𝓞 L')),
    @compatible_valuations L L' _ _ _ _ (b.comp a).toAlgebra w w' →
    ∃ β : L₂ →+* L', β.comp (algebraMap L L₂) = b.comp a ∧
      @compatible_valuations L₂ L' _ _ _ _ β.toAlgebra w₂ w'

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2
