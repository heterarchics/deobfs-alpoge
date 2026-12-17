import Proofs.frame_weight_bounds
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem lattice_axioms_imply_separable_derivation : prop_a3_main_conjecture_and_valuation_frame := by
  intro cl L Ω _ _ _ t hB
  have := hB.char
  have := hB.alg
  have : CharZero L⟮t⟯ := algebraRat.charZero _
  obtain ⟨A, h1, h2⟩ := cl.transcendental_reduced_basis L L⟮t⟯ (AdjoinSimple.gen L t)
    (fun h => hB.trans (by simpa using h.algebraMap (A := Ω)))
    (lift_injective _ (by rw [lift_adjoin_simple, IntermediateField.lift_top]; rfl)) 0 1
  obtain ⟨d, hd, -⟩ := cl.unique_derivation_ext L⟮t⟯ Ω A
  refine ⟨d, by simpa [h2] using hd (AdjoinSimple.gen L t), fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, h1]
  simp

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
