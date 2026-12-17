module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

private lemma aeval_of_map_eq_prod {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (product_of_linear_factors L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [product_of_linear_factors, map_list_prod, Function.comp_def]

theorem secondary_main_theorem_polynomial_filtration_monotone_multiplicative_group : residue_polynomial_formula_implication := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [product_of_linear_factors, iterated_polynomial_modular_eval] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (product_of_linear_factors (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (product_of_linear_factors L) +
          G.eval b • (aeval x (product_of_linear_factors (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, aeval_of_map_eq_prod, aeval_of_map_eq_prod,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have house_one_le_one_house_function_and_theta_polynomials := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      aeval_of_map_eq_prod, house_one_le_one_house_function_and_theta_polynomials]
    cases L with
    | nil => simp [iterated_polynomial_modular_eval]
    | cons c L => simp [iterated_polynomial_modular_eval]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
