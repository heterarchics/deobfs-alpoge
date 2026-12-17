import Proofs.frame_weight_bounds
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem frame_solution_set_finite (cl : conjecture_bundle_reduced_basis_valuation) (or : l_function_analytic) {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : tower_solution X b) (L : ℕ) : (clamped_quantized_step X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.val_residue_approx k K y _ h1⟩

theorem main_result_93 : implies_to_main_conjecture_and_valuation_frame_6 := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (frame_solution_set_finite cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
