module

public import Proofs.empty_module_17

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι : Type} [Fintype ι] {A B a b : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}

theorem rel_modular_law_single (h : a ≤ A) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have h₁ : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [inf_comm, ← sup_inf_assoc_of_le B h, inf_comm, M.rel_inf_eq_rel, ← M.rel_sup_right, ← sup_assoc, sup_eq_left.2 h]
  have h₂ : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel_join_left]
    exact M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm _ a B, inf_assoc A B B, inf_idem])
  rw [M.rel_add le_sup_left (sup_le h inf_le_left), h₁, h₂]

theorem rel_modular_law_pair (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_modular_law_single h B, M.rel_modular_law_single h' a, sup_comm B, sup_comm b, inf_comm B, inf_comm b,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B), M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    add_add_add_comm]
end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
