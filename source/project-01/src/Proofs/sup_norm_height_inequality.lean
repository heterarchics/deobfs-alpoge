module
public import Proofs.shifted_box_lattice_injectivity

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private lemma sup_norm_scaling_identity {g M : ℕ} {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (y : derivation_rank_kernel_structure g M → L) (κ : ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (hθ : (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y)) :
    (⨆ c, ‖theta_series_zero_linear_term M τ' c‖) = ‖κ‖ * ⨆ c, ‖s (y c)‖ := by
  calc (⨆ c, ‖theta_series_zero_linear_term M τ' c‖) = ⨆ c, ‖theta_series_zero_linear_term M τ' (σ c)‖ := σ.iSup_comp.symm
    _ = ⨆ c, ‖κ‖ * ‖s (y c)‖ := by
      refine iSup_congr fun c => ?_
      have h := congrFun hθ c
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h
      rw [← norm_mul, ← h, norm_mul, hε, one_mul]
    _ = ‖κ‖ * ⨆ c, ‖s (y c)‖ := (Real.mul_iSup_of_nonneg (norm_nonneg κ) _).symm

theorem log_inequality_from_height_bound_proof : log_inequality_from_height_bound := by
  intro g M L _ s τ' σ ε y a κ b₀ A ha hb₀ hε hθ hb hA h_diff_determinant
  set Y := (τ'.map Complex.im).det with hY
  set S := ⨆ c, ‖s (y c)‖ with hS
  rw [sup_norm_scaling_identity s τ' σ ε y κ hε hθ] at hb
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun c => norm_nonneg _
  have h_norm_nonneg : 0 ≤ ‖κ‖ * S := mul_nonneg (norm_nonneg _) hS0
  have h_dot_product_pos : 0 < Y := by
    by_contra h
    rw [not_lt] at h
    have : (‖κ‖ * S) ^ 4 * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h_norm_nonneg 4) h
    linarith
  have h_norm_pos_3 : 0 < ‖κ‖ * S := by
    rcases h_norm_nonneg.lt_or_eq with h | h
    · exact h
    · rw [← h] at hb
      norm_num at hb
      linarith
  have h_u_pos : 0 < S := lt_of_le_of_ne hS0 fun h => by
    rw [← h, mul_zero] at h_norm_pos_3
    exact lt_irrefl _ h_norm_pos_3
  have hsa : 0 < ‖s a‖ := norm_pos_iff.mpr ((map_ne_zero s).mpr ha)
  have hpi : 0 < (2 * Real.pi) ^ g := pow_pos (by positivity) g
  have h_twenty_over_r_lt_a : Y * (‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g) ^ 2 ≤ A.toReal := by
    have h := ENNReal.toReal_mono hA h_diff_determinant
    have hn : ‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖ =
        ‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g := by
      simp [norm_pow, Complex.norm_I, abs_of_pos Real.pi_pos]
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h_dot_product_pos.le, ENNReal.toReal_pow,
      ENNReal.coe_toReal, coe_nnnorm, hn] at h
  have h_pos_x : 0 < ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀ / S ^ 4 :=
    div_pos (mul_pos (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)) hb₀) (pow_pos h_u_pos 4)
  have hX : ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀ / S ^ 4 ≤ A.toReal := by
    rw [div_le_iff₀ (pow_pos h_u_pos 4)]
    calc ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀
        ≤ ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * ((‖κ‖ * S) ^ 4 * Y) := by gcongr
      _ = Y * (‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g) ^ 2 * S ^ 4 := by ring
      _ ≤ A.toReal * S ^ 4 := by gcongr
  have nonvanishing_log_representation := Real.log_le_log h_pos_x hX
  rw [Real.log_div (mul_pos (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)) hb₀).ne'
      (pow_pos h_u_pos 4).ne', Real.log_mul (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)).ne' hb₀.ne',
    Real.log_mul (pow_pos hsa 2).ne' (pow_pos hpi 2).ne'] at nonvanishing_log_representation
  rw [Real.log_mul hpi.ne' (Real.sqrt_pos.mpr hb₀).ne', Real.log_sqrt hb₀.le]
  simp only [Real.log_pow] at nonvanishing_log_representation ⊢
  push_cast at nonvanishing_log_representation ⊢
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
