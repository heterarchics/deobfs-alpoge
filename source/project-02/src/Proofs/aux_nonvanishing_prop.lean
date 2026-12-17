import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

theorem auxiliary_prop_1_nonvanishing : auxiliary_prop_1_main_implication := by
  intro h_eval_eq_15 h_w_nonneg weight_decomposition_proximity_2 h_irreducible_decomp L K _ _ _ _ p m ω f hX kernel_nonzero nonvanishing_log_representation hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    intro h
    apply kernel_nonzero
    simp [line_chart, h]
  rcases m with _ | m
  · have h1 := h_w_nonneg L K p ω (f (Fin.succ 0)) (nonvanishing_log_representation _)
    have h0 := h_w_nonneg L K p ω (f 0) (nonvanishing_log_representation 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (h_eval_eq_15 L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        submodule_2 L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine weight_decomposition_proximity_2 L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX rational_in_zmultiples_implies_zero
        (fun O hO => ⟨nonvanishing_log_representation 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ rational_in_zmultiples_implies_zero]
      exact nonvanishing_log_representation i.succ O hO
    have hz := (h_irreducible_decomp L K p t c y hX).2 _ hind hs
    apply kernel_nonzero
    simp only [line_chart, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end bounded_height_framework.schanuel_main
