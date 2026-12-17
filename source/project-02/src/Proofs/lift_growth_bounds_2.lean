import Proofs.derivation_height_bundle
import Proofs.fast_growing_iterate_bounds

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open bounded_height_framework.V.algebraic_independence_bounding

theorem height_one_set {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have wronskian_valuation_bounds : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have h_pow_le_3 : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_iterate_product_bound_2 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ wronskian_valuation_bounds
  have h1 : g + 1 ≤ G^[2] g := by have := h.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_double_iterate g)
  have p_ge_five : (g + 1) ^ 5 ≤ G^[3] g := h.two_pow_q_le_C h1 h5
  have h_thousand_le : G g ≤ G^[3] g := h.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.entropy_subadditive p_ge_five h_thousand_le
  have h_g_le_g_prime : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.iterate_bound_apply_g hg'
  have h_coeff_eq_15 : 1 ≤ G^[5] g := by have := h.iterate_growth_bound_growing_function_iteration_bounds 5 g; omega
  have bound_add_diophantine_approximation_bounds_7 : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.c_plus_8_le_C h_g_le_g_prime h_coeff_eq_15
  have hgg : g ≤ G^[6] g := h.le_iterate_self 6 g
  have h_g_sq_le_iterate : g * g ≤ G^[7] g := h.entropy_subadditive hgg hgg
  have h_derivation_bounds : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up h_g_le_g_prime (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.entropy_subadditive h_g_sq_le_iterate h_derivation_bounds
  exact ⟨wronskian_valuation_bounds, h_pow_le_3.trans hm, h_iterate_product_bound_2.trans hm, (h.up bound_add_diophantine_approximation_bounds_7 (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
