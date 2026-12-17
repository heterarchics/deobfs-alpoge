import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dirichlet_series_mangoldt
import Proofs.vonmangoldt_lseries_bound

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private lemma von_mangoldt_lseries_term_real_cast (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n) σ]
    norm_cast

theorem von_mangoldt_lseries_summable (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  unfold LSeriesSummable at h
  have he : LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) :=
    funext (von_mangoldt_lseries_term_real_cast σ)
  rw [he] at h
  exact Complex.summable_ofReal.mp h

theorem von_mangoldt_lseries_nonneg (σ : ℝ) : 0 ≤ dirichlet_series_von_mangoldt σ := by
  unfold dirichlet_series_von_mangoldt
  exact tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

theorem von_mangoldt_lseries_bound_11_10 (σ : ℝ) (hσ : 2 ≤ σ) : dirichlet_series_von_mangoldt σ ≤ 11 / 10 := by
  have hc : ∀ n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      1 * ArithmeticFunction.vonMangoldt n := by
    intro n
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, one_mul]
  have hb := Core.lseries_norm_bound_vonmangoldt (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 1 hc
    (σ : ℂ) (by simpa using hσ)
  have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      ((dirichlet_series_von_mangoldt σ : ℝ) : ℂ) := by
    unfold LSeries dirichlet_series_von_mangoldt
    rw [Complex.ofReal_tsum]
    exact tsum_congr (von_mangoldt_lseries_term_real_cast σ)
  rw [hL, Complex.norm_real, Real.norm_eq_abs] at hb
  have := le_abs_self (dirichlet_series_von_mangoldt σ)
  linarith

theorem lseries_norm_bound_von_mangoldt (c : ℕ → ℂ) (d : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (σ : ℝ) (hσ : 1 < σ) :
    ‖LSeries c (σ : ℂ)‖ ≤ d * dirichlet_series_von_mangoldt σ := by
  have hle : ∀ n : ℕ, ‖LSeries.term c (σ : ℂ) n‖ ≤
      d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    intro n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, Complex.ofReal_re]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hc n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have theorem_aux : Summable fun n : ℕ => d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) :=
    (von_mangoldt_lseries_summable σ hσ).mul_left d
  have hsn : Summable fun n : ℕ => ‖LSeries.term c (σ : ℂ) n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle theorem_aux
  unfold LSeries dirichlet_series_von_mangoldt
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle theorem_aux)

end zeta_zero_counting_bounds
end invariant_function_structure
