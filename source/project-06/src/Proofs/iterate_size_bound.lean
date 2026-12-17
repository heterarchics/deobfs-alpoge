import Proofs.transcendence_degree_bounds_2
import Proofs.tower_function_monotonicity

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V.height_bound_roth_theorem tower_function_monotonicity

namespace size_growth_bounds

theorem size_add_bound {a b L : ℕ} (hb : b + 2 ≤ size L) : function_growth_bounds a b + 2 ≤ size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [function_growth_bounds]
  generalize 10 ^ 5 * (a + 1) = E
  change b + 2 ≤ 2 ^ 2 ^ L at hb
  change (b + 2) ^ 2 ^ E + 2 ≤ 2 ^ 2 ^ (L + (E + 1))
  have h1 : (b + 2) ^ 2 ^ E ≤ 2 ^ 2 ^ (L + E) :=
    calc (b + 2) ^ 2 ^ E ≤ (2 ^ 2 ^ L) ^ 2 ^ E := Nat.pow_le_pow_left hb _
      _ = 2 ^ 2 ^ (L + E) := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ≤ 2 ^ 2 ^ (L + E) := Nat.le_self_pow (by positivity) 2
  have h3 : 2 ^ 2 ^ (L + (E + 1)) = 2 ^ 2 ^ (L + E) * 2 ^ 2 ^ (L + E) := by
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.add_assoc]
  rw [h3]
  generalize 2 ^ 2 ^ (L + E) = v at h1 h2 ⊢
  nlinarith

theorem iterate_monotone_in_exponent_height_bounds_transfer {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact iterate_monotone_in_exponent_height_bounds_transfer hf m (hf b L hb)

theorem g_plus_two_le_size_g (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end size_growth_bounds

open size_growth_bounds in
theorem namespace_assembly_transcendence_degree_height_bounds_2 : transcendence_degree_height_bounds.size_growth_bounds := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((function_growth_bounds (g + 1))^[K])^[(2 * (function_growth_bounds (g + 1))^[K] ((function_growth_bounds (g + 1))^[K] g) + 1) *
    (function_growth_bounds (g + 1))^[K] g] g ≤ size (depth g)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  have reduce_polynomial_identity_to_S : ∀ b L, b + 2 ≤ size L → function_growth_bounds (g + 1) b + 2 ≤ size (L + s) := by
    intro b L hb
    rw [← hs]
    exact size_add_bound hb
  have h_tendsto_sum : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := g_plus_two_le_size_g g
  have hP : (function_growth_bounds (g + 1))^[K + K] g ≤ sub_fin_succ 2 (g + (K + K) * s) := by
    have := iterate_monotone_in_exponent_height_bounds_transfer reduce_polynomial_identity_to_S (K + K) hg0
    exact (by omega : (function_growth_bounds (g + 1))^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : (function_growth_bounds (g + 1))^[K] g ≤ sub_fin_succ 2 (g + (K + K) * s) := by
    have := iterate_monotone_in_exponent_height_bounds_transfer reduce_polynomial_identity_to_S K hg0
    exact (by omega : (function_growth_bounds (g + 1))^[K] g ≤ size (g + K * s)).trans (tower_monotone_right 2 (by omega))
  generalize (function_growth_bounds (g + 1))^[K + K] g = P at hP ⊢
  generalize (function_growth_bounds (g + 1))^[K] g = Q at hQ ⊢
  have h3 := iterate_monotone_in_exponent_height_bounds_transfer reduce_polynomial_identity_to_S (K * ((2 * P + 1) * Q)) hg0
  have h_closed_ball_prop : P + P ≤ sub_fin_succ 2 (g + (K + K) * s + 1) := tower_succ_bound_sum hP hP (by omega) (by omega)
  have two_p_ne_zero : 2 * P + 1 ≤ sub_fin_succ 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact tower_succ_bound_add h_closed_ball_prop (by omega)
  have hN : (2 * P + 1) * Q ≤ sub_fin_succ 2 (g + (K + K) * s + 3) := tower_succ2_bound_product two_p_ne_zero hQ (by omega) (by omega)
  have hD : K * s ≤ sub_fin_succ 2 (g + (K + K) * s) := tower_le_implies_le_of_le (by omega)
  have h_nonneg_product_9 : K * ((2 * P + 1) * Q) * s ≤ sub_fin_succ 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact tower_succ2_bound_product hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ sub_fin_succ 2 (10 ^ 24 * (g + 2) ^ 2) :=
    tower_succ_bound_sum (tower_le_implies_le_of_le (Nat.le_add_right g ((K + K) * s))) h_nonneg_product_9 (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (tower_monotone_right 2 h4))

end bounded_height_framework.transcendence_degree_height_bounds
