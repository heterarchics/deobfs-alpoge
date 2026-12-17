module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma height_nonneg_height_reduction_main_theorem (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma one_le_one_plus_log_discriminant : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma log_1728_le_8 : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem height_bound_implication_six_proof : main_implication_6_diophantine_approximation_and_torsion := by
  intro hR hT A hA F _ _ W p hΔ hp h_extra_31 h_det_norm_lower_bound
  have h_intro_56 := hA (finrank ℚ F) F rfl W hΔ
  have h_bound_41 := hR F W p hΔ hp (by omega) h_det_norm_lower_bound
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := one_le_one_plus_log_discriminant (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (j_invariant_variant W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_extra_31
  have fraction_surj : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_mul_le_mul_15 := mul_le_mul_of_nonneg_right fraction_surj (height_nonneg_height_reduction_main_theorem (j_invariant_variant W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (naive_height W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have last_witness : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [constant_eighty, linear_transform_A, Nat.cast_ofNat] at h_bound_41 ⊢
  push_cast
  linarith [log_1728_le_8]

end valuation_height_bounds_4.diophantine_approximation_and_torsion
