module
public import Proofs.sieve_data_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_inequality_under_automorphism (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) ≤ NumberField.house x := by
  unfold NumberField.house
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at]
  exact NumberField.norm_embedding_le_house x (φ.comp τ.toRingEquiv.toRingHom)

theorem house_equality_under_automorphism (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) = NumberField.house x := by
  refine le_antisymm (house_inequality_under_automorphism τ x) ?_
  simpa using house_inequality_under_automorphism τ.symm (τ x)

theorem house_invariance_on_ring_of_integers (τ : L ≃ₐ[ℚ] L) (u : 𝓞 L) :
    NumberField.house (((τ • u : 𝓞 L)) : L) = NumberField.house (u : L) := by
  have h : (((τ • u : 𝓞 L)) : L) = τ (u : L) := rfl
  rw [h, house_equality_under_automorphism]

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
