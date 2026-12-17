import Proofs.weight_bound_inductive_step

namespace bounded_height_framework.A
open bounded_height_framework.height_bound_monomial_system

theorem parameter_inequality_chain_top_level : parameter_inequality_chain_weight_bound_inductive_estimates := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : threshold_k d r s l m κ = 100 * (Q * X) := by rw [threshold_k, hX, hQ]; ring
  have hK : helper_expr_b r s l m = 36 * (r ^ 4 * (spectral_decomposition_core m * (l + s))) := by rw [helper_expr_b]; ring
  have hG : κ + 1 ≤ exists_renaming_subgroup d κ (d + 1) := by
    rw [exists_renaming_subgroup]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : exists_renaming_subgroup d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have norm_inv_two_real_le_one : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_sq_le_pow4 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_four_q_le_a_sq : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have image_bound_2 : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have h_x_le_qx : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : spectral_decomposition_core m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have h_spectral_bound : r ^ 4 * (spectral_decomposition_core m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ h_four_q_le_a_sq)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end bounded_height_framework.A
