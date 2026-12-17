module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace valuation_height_bounds_3.derivation_height_main.primitive_element_discriminant_bounds
open bounded_height_framework.V.algebraic_independence_bounding

def factorial_power_bound_matrix_quadratic_forms_3 (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem tower_inequalities {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * factorial_power_bound_matrix_quadratic_forms_3 (n * m) c g ≤ G' (g + n) := by
  have hG := left_kernel_of_one_minus_eps.1
  have hL : Lift G G' := level_relation.lift (i := 0) left_kernel_of_one_minus_eps
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have house_pow_le_pow_house : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.lift_iterate_monotone (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.le_iterate_self 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.le_iterate_self 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.grows_at_least_b_plus_two b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans house_pow_le_pow_house
  have hN : n * m ≤ G^[2] b := hG.entropy_subadditive hn1 hm1
  have exponential_inverse_for_level_two : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.two_pow_q_le_C house_pow_le_pow_house h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.entropy_subadditive exponential_inverse_for_level_two (hG.up hg1 (by norm_num)))
  have h_c_sq_bound : c + 1 ≤ G^[4] b := hG.c_plus_8_le_C hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.two_pow_q_le_C h_c_sq_bound (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.c_plus_8_le_C hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.two_pow_leq_growth hg2
  have h_dual_bound : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.entropy_subadditive (hG.up hg2 (by norm_num)) hcg
  have h_p_adic_completion : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.entropy_subadditive h_dual_bound (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.two_pow_q_le_C hN (hG.up h2 (by norm_num))
  have h_divisibility_3 : 2 ^ (n * m) ≤ G^[3] b := hG.two_pow_leq_growth hN
  have homogeneous_ideal_mem : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.entropy_subadditive hN2 h_divisibility_3
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.two_pow_q_le_C h_p_adic_completion (hG.up hN (by norm_num))
  have power_bound_g_le_iterate : factorial_power_bound_matrix_quadratic_forms_3 (n * m) c g ≤ G^[9] b := hG.entropy_subadditive (hG.up homogeneous_ideal_mem (by norm_num)) hBN
  have hT : n * m * factorial_power_bound_matrix_quadratic_forms_3 (n * m) c g ≤ G^[10] b := hG.entropy_subadditive (hG.up hN (by norm_num)) power_bound_g_le_iterate
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end valuation_height_bounds_3.derivation_height_main.primitive_element_discriminant_bounds
