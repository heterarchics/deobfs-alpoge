import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace adjoin_generation

theorem adjoin_pair_generates_top {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (a b : Ω) :
    adjoin k {(⟨a, subset_adjoin k _ (by simp)⟩ : adjoin k ({a, b} : Set Ω)),
      ⟨b, subset_adjoin k _ (by simp)⟩} = ⊤ := by
  apply map_injective (adjoin k ({a, b} : Set Ω)).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, Set.image_pair]
  rfl

end adjoin_generation

theorem adjoin_generation : existence_of_transcendental_pair := by
  intro k _ G
  let x0 : AlgebraicClosure (RatFunc k) := algebraMap (RatFunc k) _ RatFunc.X
  obtain ⟨residual_vector, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x0 G) two_pos
  let E := adjoin k ({x0, residual_vector} : Set (AlgebraicClosure (RatFunc k)))
  refine ⟨E, inferInstance, inferInstance, ⟨x0, subset_adjoin k _ (by simp)⟩,
    ⟨residual_vector, subset_adjoin k _ (by simp)⟩, ?_, ?_, adjoin_generation.adjoin_pair_generates_top x0 residual_vector⟩
  · have h1 : Transcendental k x0 :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).2
        RatFunc.transcendental_X
    exact fun h ↦ h1 ((isAlgebraic_algHom_iff E.val E.val.injective).2 h)
  · apply Subtype.val_injective
    rw [IntermediateField.coe_pow]
    change residual_vector ^ 2 = E.val (aeval _ G)
    rw [← aeval_algHom_apply]
    exact hy0

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
