module
public import Proofs.abc_conjecture_fermat

@[expose] public section

namespace valuation_height_bounds_4

private lemma rational_identity_six_plus_delta {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * (6 / (1 - 5 * (δ / (36 + 5 * δ)))) = 6 + δ := by
  have h : (36 + 5 * δ) ≠ 0 := by positivity
  have h1 : 1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

theorem epsilon_approximation_implies_curve_height_bound_valuation_height_bounds_5_3 : epsilon_approximation_implies_curve_height_bound_valuation_height_bounds_5_2 := by
  intro h_extra_19 δ hδ
  have h_radical_pos : 0 < 36 + 5 * δ := by positivity
  obtain ⟨K, hK⟩ := h_extra_19 (δ / (36 + 5 * δ)) (div_pos hδ h_radical_pos)
    (by rw [div_lt_iff₀ h_radical_pos]; linarith)
  set ε : ℝ := δ / (36 + 5 * δ)
  set p : ℝ := 6 / (1 - 5 * ε)
  have exp_nilpotent_intertiner : (1 + ε) * p = 6 + δ := rational_identity_six_plus_delta hδ
  refine ⟨6 ^ 12 * (|K| * 36 ^ (1 + ε)) ^ p, fun W hΔ hW => ?_⟩
  have hN : (0 : ℝ) ≤ curve_radical_bound W := Nat.cast_nonneg _
  have h_radical_nonneg : (0 : ℝ) ≤ 36 * (curve_radical_bound W : ℝ) := by positivity
  have habs : |K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)| =
      |K| * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h_radical_nonneg _)]
  calc ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ)
      ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        exact_mod_cast max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    _ ≤ 6 ^ 12 * (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ p := hK W hΔ hW
    _ ≤ 6 ^ 12 * (|K| * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← habs]
        exact (le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)
    _ = 6 ^ 12 * (|K| * 36 ^ (1 + ε)) ^ p * (curve_radical_bound W : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow (by norm_num) hN, ← mul_assoc,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hN _), ← Real.rpow_mul hN, exp_nilpotent_intertiner,
          mul_assoc]

end valuation_height_bounds_4
