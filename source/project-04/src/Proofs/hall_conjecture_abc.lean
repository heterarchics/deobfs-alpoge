module
public import Proofs.abc_conjecture_fermat

public section

namespace valuation_height_bounds_4

private lemma delta_fraction_bounds (δ : ℝ) (hδ : 0 < δ) :
    0 < δ / (12 + 5 * δ) ∧ δ / (12 + 5 * δ) < 1 / 5 := by
  have h : 0 < 12 + 5 * δ := by linarith
  refine ⟨div_pos hδ h, ?_⟩
  rw [div_lt_div_iff₀ h (by norm_num)]
  linarith

private lemma arithmetic_identity (δ : ℝ) (hδ : 0 < δ) :
    (1 + δ / (12 + 5 * δ)) * ((1 - 5 * (δ / (12 + 5 * δ))) / 2)⁻¹ = 2 + δ := by
  have h : (12 + 5 * δ) ≠ 0 := by linarith
  field_simp
  ring

private lemma abs_x_cubed_le_max_bound (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma hall_conjecture_inequality_valuation_height_bounds_5_2 (ε K : ℝ) (hε : ε < 1 / 5) (hK : hall_conjecture_inequality_valuation_height_bounds_5_3 ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (abs_x_cubed_le_max_bound x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

theorem main_theorem_instance_valuation_height_bounds_5_2 : hall_conjecture_implies_abc_weak := by
  intro cubic_diophantine_bound_for_helper_fn δ hδ
  obtain ⟨hε0, epsilon_minus_one_mem⟩ := delta_fraction_bounds δ hδ
  set ε := δ / (12 + 5 * δ) with hε
  obtain ⟨K, hK⟩ := cubic_diophantine_bound_for_helper_fn ε hε0 epsilon_minus_one_mem
  set a := (1 - 5 * ε) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  refine ⟨K ^ a⁻¹, fun x y hxy => ?_⟩
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have transition_matrix_existence : 0 < k := by
    rw [hk, abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact hxy
  have log_bound : |(x : ℝ)| ^ a ≤ K * k ^ (1 + ε) := hall_conjecture_inequality_valuation_height_bounds_5_2 ε K epsilon_minus_one_mem hK x y hxy
  have hkp : 0 < k ^ (1 + ε) := Real.rpow_pos_of_pos transition_matrix_existence _
  have hK0 : 0 ≤ K := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : K * k ^ (1 + ε) < 0 := mul_neg_of_neg_of_pos hneg hkp
    linarith [Real.rpow_nonneg (abs_nonneg (x : ℝ)) a]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) log_bound (inv_nonneg.mpr ha0.le)
    _ = K ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 hkp.le, ← Real.rpow_mul transition_matrix_existence.le]
    _ = K ^ a⁻¹ * k ^ (2 + δ) := by
        rw [ha, hε, arithmetic_identity δ hδ]

end valuation_height_bounds_4
