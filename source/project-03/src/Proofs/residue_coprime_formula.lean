module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

theorem residue_coprime_formula_implication_polynomial_filtration_monotone_multiplicative_group_3 : residue_coprime_formula_implication_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro hT k K _ _ _ R x B hR L G V Q hL hQ ⟨U, hU⟩
  have hx : ∀ F : k[X], F ≠ 0 → aeval x F ≠ 0 := fun F hF h => hR.transcendental ⟨F, hF, h⟩
  rcases eq_or_ne Q 0 with rfl | h_log_height_nonneg_2
  · obtain rfl : L = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun b hb => hQ b (hL b hb) (eval_zero)
    simp [iterated_polynomial_modular_eval]
  have hP : aeval x (product_of_linear_factors L) ≠ 0 :=
    hx _ (List.prod_ne_zero (by simp [X_sub_C_ne_zero]))
  have h1 : aeval x V * aeval x Q + aeval x (product_of_linear_factors L) * aeval x U = 1 := by
    have h := congrArg (aeval x) hU
    simp only [map_sub, map_one, map_mul] at h
    linear_combination -h
  have hsplit : aeval x G / (aeval x (product_of_linear_factors L) * aeval x Q) =
      aeval x (G * V) / aeval x (product_of_linear_factors L) + aeval x (G * U) / aeval x Q := by
    rw [div_add_div _ _ hP (hx Q h_log_height_nonneg_2), map_mul, map_mul]
    congr 1
    linear_combination -aeval x G * h1
  rw [hsplit, map_add, hT k K R x B hR L _ hL, hR.reg _ _ hQ, add_zero]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
