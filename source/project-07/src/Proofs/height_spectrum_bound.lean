module
public import Proofs.height_spectrum_log_sum
public import Proofs.height_decomposition_valuation
public import Proofs.weighted_log_norm_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem height_spectrum_bound_valuation_height_bounds_5 {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {B C : ℝ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hp : 1 ≤ p) (hN : 0 < N)
    (hBC : B ≤ C) (hA : (A / p : ℝ) ≤ B * N) (hρ : ρ ≠ 0) (hg : ∀ w, 0 ≤ g w)
    (cl_plus_aj_bound : ∀ w, height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ j₁ j₂ w (g w))
    (gauss_theta_result : ∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) :
    (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)) / finrank ℚ L ≤
      C * (ht j₁ + ht j₂ + log p ^ 3) := by
  classical
  set d : ℝ := (finrank ℚ L : ℝ) with hd
  set S := ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)
  set P₁ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(valuation_log_at w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₁
  set P₂ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(valuation_log_at w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₂
  have hG := weighted_log_norm_inequality hN hg cl_plus_aj_bound
  rw [height_one_spectrum_log_sum_valuation_height_bounds_5_3 hρ] at hG
  have hH₁ := finrank_mul_logHeight_eq j₁
  have hH₂ := finrank_mul_logHeight_eq j₂
  have h_p1_ne_zero : 0 ≤ P₁ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have alg_map_ne_zero : 0 ≤ P₂ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have hcard : (Fintype.card (L →+* ℂ) : ℝ) = d := by
    rw [hd, NumberField.Embeddings.card L ℂ]
  have hsum : ∑ σ : L →+* ℂ, log ‖σ ρ‖ ≤
      C * N * (∑ σ : L →+* ℂ, log⁺ ‖σ j₁‖ + ∑ σ : L →+* ℂ, log⁺ ‖σ j₂‖ + d * log p ^ 3) := by
    calc ∑ σ : L →+* ℂ, log ‖σ ρ‖
        ≤ ∑ σ : L →+* ℂ, C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3) :=
          Finset.sum_le_sum fun σ _ => gauss_theta_result σ
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN
  have finrank_pos_2 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have h_approx_9 : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  have hAC : (A / p : ℝ) ≤ C * N := hA.trans (mul_le_mul_of_nonneg_right hBC h_pos_n.le)
  have h_main_2 : (A / p : ℝ) * (P₁ + P₂) ≤ C * N * (P₁ + P₂) :=
    mul_le_mul_of_nonneg_right hAC (add_nonneg h_p1_ne_zero alg_map_ne_zero)
  have v_le_bound_expr : (N : ℝ) * S ≤ (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) := by
    have : (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) =
        C * N * (d * ht j₁ + d * ht j₂ + d * log p ^ 3) := by ring
    rw [this, hH₁, hH₂]
    linarith
  have hS : S ≤ d * (C * (ht j₁ + ht j₂ + log p ^ 3)) := le_of_mul_le_mul_left v_le_bound_expr h_pos_n
  rw [div_le_iff₀ finrank_pos_2]
  linarith

end valuation_height_bounds_4
