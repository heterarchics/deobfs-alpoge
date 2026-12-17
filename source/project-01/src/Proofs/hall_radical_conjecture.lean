module
public import Proofs.abc_conjecture_fermat

public section

namespace valuation_height_bounds_3

open Real

private lemma arithmetic_identity {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h1 : 1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
    field_simp
    ring
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [h1, h2]
  field_simp
  ring

private lemma power_inequality_bound_valuation_height_bounds_5 {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have h_sc_reaches : 0 ≤ N ^ b := rpow_nonneg hN b
  have analytic_at_m : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow analytic_at_m.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK h_sc_reaches, ← rpow_mul hN]

theorem hall_radical_implies_opaque_result : hall_radical_implies_opaque_strong_abc := by
  intro h_extra_37 δ hδ
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have epsilon_minus_one_mem : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨K, hK⟩ := h_extra_37 _ hε0 epsilon_minus_one_mem
  refine ⟨K ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹, fun x y hxy h_main_bound_3 => ?_⟩
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := power_inequality_bound_valuation_height_bounds_5 hM (Nat.cast_nonneg _) ha (hK x y hxy h_main_bound_3)
  rwa [arithmetic_identity hδ] at h

end valuation_height_bounds_3
