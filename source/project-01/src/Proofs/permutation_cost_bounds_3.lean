import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open bounded_height_framework_2.V.height_bound_roth_theorem

namespace total_cost_bound

theorem sum_bound_by_nine (A k : ℕ) (hk : k ≤ 6) : 1 + threshold_power A 1 + threshold_power A k ≤ threshold_power A 9 := by
  unfold threshold_power
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have reduction_coordinate_height_dichotomy : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h_sub_ne_zero : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have h_cube_lower_bound : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem scaled_sum_bound_by_nine (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + threshold_power A 1 + threshold_power A k ≤ threshold_power A 9 * m * L := by
  have hc := sum_bound_by_nine A k hk
  calc L + threshold_power A 1 + threshold_power A k ≤ (1 + threshold_power A 1 + threshold_power A k) * L := by nlinarith
    _ ≤ threshold_power A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ threshold_power A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end total_cost_bound

open total_cost_bound in
theorem germ_depth_property_holds : total_cost_bound := by
  intro hR hM 𝒢 a β X L J _ hD
  have h_bound_mono_exp := (hR ℚ 𝒢 (iterate_Q a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, a_jl_decomposition, hL, -⟩ := hD
  have hm : 0 < summand_weight (a ^ 2 + 1) (iterate_Q a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (iterate_Q a β) (iterate_Q a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, h_val_compat_3, -⟩ := h_bound_mono_exp.2 (iterate_Q a β) (L + threshold_power (iterate_Q a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) k ≤ depth a β * L := by
    unfold depth
    exact scaled_sum_bound_by_nine _ k L _ hk hL hm
  exact ⟨h_val_compat_3 6 (hk 6 le_rfl), h_val_compat_3 2 (hk 2 (by norm_num))⟩

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
