module
public import Proofs.cross_ratio_equivalence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

theorem composition_of_equiv_relations_height_conjectures_and_cross_ratio_3 : composition_of_equiv_relations_height_conjectures_and_cross_ratio_2 := by
  intro F _ δ f g h M N hfg hgh x
  have hmul : ((N * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (N : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) := Units.val_mul N M
  rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgh, hfg]

end bounded_height_framework.height_conjectures_and_cross_ratio
