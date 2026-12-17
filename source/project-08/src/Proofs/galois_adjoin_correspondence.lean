module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

open Module

private theorem galois_fixes_adjoin_valuation_height_bounds_5 {F E : Type} [Field F] [Field E] [Algebra F E] {S : Set E}
    {σ : E ≃ₐ[F] E} (h : ∀ x ∈ S, σ x = x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem galois_correspondence_from_representation_valuation_height_bounds_5_3 : galois_correspondence_from_representation_valuation_height_bounds_5_2 := by
  intro F _ _ G _ r S hS hr
  have : Finite S := hS
  have existence_of_differentiable_determinant_function : (IntermediateField.adjoin F S).fixingSubgroup = r.ker := by
    ext σ
    rw [MonoidHom.mem_ker, hr, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin F S hx), galois_fixes_adjoin_valuation_height_bounds_5⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, ?_, ?_, existence_of_differentiable_determinant_function⟩
  · rw [← InfiniteGalois.normal_iff_isGalois, existence_of_differentiable_determinant_function]
    infer_instance
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, existence_of_differentiable_determinant_function, Subgroup.index_ker]

end valuation_height_bounds_4
