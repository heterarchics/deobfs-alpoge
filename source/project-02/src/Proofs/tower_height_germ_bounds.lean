import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial NumberField Module Matrix Height bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem
open Fintype (card)

private theorem as_power_of_two (a β : ℕ) :
    iterate_Q a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [iterate_Q, tower_exponent_bound_height_bound_roth_theorem, exponential_bound_height_bound_roth_theorem, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem tower_height_lower_bound (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem tower_height_upper_bound (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ iterate_Q a β := by
  refine (tower_height_lower_bound a β).trans ?_
  rw [as_power_of_two]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem tower_height_linear_bound (A L : ℕ) (hL : 0 < L) : L + threshold_power A 1 + threshold_power A 1 ≤ threshold_power A 9 * L := by
  unfold threshold_power
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have z_sub_x_ne_zero : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have h_sub_ne_zero : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, h_sub_ne_zero]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl z_sub_x_ne_zero
  nlinarith

private theorem germ_depth_extension (hR : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.commutator_square_condition (iterate_Q a β) X L (depth a β * L) J) :
    𝒢.commutator_square_condition (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1)
      (summand_weight (a ^ 2 + 1) (iterate_Q a β) * (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1)) J := by
  have ⟨hs, a_jl_decomposition, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (iterate_Q a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc summand_weight (a ^ 2 + 1) (iterate_Q a β) * (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1)
      ≤ summand_weight (a ^ 2 + 1) (iterate_Q a β) * (threshold_power (iterate_Q a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (tower_height_linear_bound _ L hL)
    _ = threshold_power (iterate_Q a β) 9 * summand_weight (a ^ 2 + 1) (iterate_Q a β) * L := by ring

theorem main_result_placeholder_germ_extension_and_height_bounds : germ_wronskian_bound := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD frobenius_twist_evaluation h_jacobian_comp
  have hk := tower_height_upper_bound a β
  have transition_matrix_existence : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (iterate_Q a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1) J (Fin N) f₀ hs transition_matrix_existence hk (germ_depth_extension hR 𝒢 a β X L J hD)
    frobenius_twist_evaluation h_jacobian_comp
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
