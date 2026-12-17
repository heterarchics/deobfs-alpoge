module

public import Proofs.integral_exponential_decay
public import Proofs.laplace_integrability_2
public import Proofs.zeta_nonvanishing_half

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem vector_entries_positive : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

theorem laplace_transform_identity {L : NNReal} (hL : LipschitzOnWith L log_transformed_prime_integral (Ici 0))
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), (specific_real_function_via_integral_transform t : ℂ) * Complex.exp (-s * t) =
      12 * ((∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-1 * t)) / (1 - s) -
        24 * ((∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-2 * t)) / (2 - s) +
        12 * ((∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-3 * t)) / (3 - s) := by
  have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
    intro k hk
    have h2 := congrArg Complex.re hk
    fin_cases k <;> simp at h2 <;> linarith
  have h1 := laplace_transform_of_integral_transform (a := ![12, -24, 12]) vector_entries_positive hL hs hsr
  simp only [Fin.sum_univ_three] at h1
  simp only [specific_real_function_via_integral_transform]
  rw [h1]
  simp
  ring

theorem rational_function_analytic {a k s : ℂ} (hs : k - s ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => a / (k - z)) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) hs

end additive_combinatorics_sieve
