module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

theorem resultant_properties_implication_holds : resultant_properties_implication := by
  intro hb
  refine ⟨fun k A _ _ _ F L G n hL hG => ?_, fun A A' _ _ f L G => ?_⟩
  · induction L generalizing G with
    | nil => exact zero_mem _
    | cons b L ih =>
      have hb₁ : b ∈ F.level 1 := hL b List.mem_cons_self
      cases L with
      | nil => exact (hb k A F).2.2.2.1 n b G hb₁ hG
      | cons c L =>
        rw [iterated_polynomial_modular_eval]
        exact ih _ (fun d hd => hL d (List.mem_cons_of_mem b hd))
          ((hb k A F).2.2.2.2 n b G hb₁ hG)
  · induction L generalizing G with
    | nil => simp [iterated_polynomial_modular_eval]
    | cons b L ih =>
      cases L with
      | nil => simp [iterated_polynomial_modular_eval, eval_map, eval₂_at_apply]
      | cons c L =>
        rw [iterated_polynomial_modular_eval, ih]
        simp only [List.map_cons, iterated_polynomial_modular_eval, map_divByMonic f (monic_X_sub_C b),
          Polynomial.map_sub, map_X, map_C]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
