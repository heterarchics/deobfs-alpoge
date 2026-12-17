import Proofs.germ_extension_height_bounds_2

namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open Fintype (card)

theorem germ_card_bound_instance : germ_card_bound := by
  intro F _ 𝒢 σ _ d a c hle hT
  have hinj : Function.Injective 𝒢.T := 𝒢.basis.1.injective
  choose g hg using hT
  have hginj : Function.Injective g := fun i j h => hinj (by rw [← hg i, ← hg j, h])
  have hs : 𝒢.s ≤ card σ * d := by simpa using Fintype.card_le_of_injective g hginj
  have hsq : card σ * d ≤ a ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨hs.trans hsq, hsq⟩

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
