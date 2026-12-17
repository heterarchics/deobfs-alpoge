import Proofs.fiber_sum_radical_condition
import Mathlib.NumberTheory.Padics.PadicNorm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition.padic_norm_integrality
open NumberField Polynomial

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

theorem integral_element_has_unit_valuation {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem unit_valuation_implies_integral {x : F} (h : ∀ w : FinitePlace F, w x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation F x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

variable {w : FinitePlace F} {p n : ℕ}

theorem padic_norm_pow_le_one (complex_sign_to_zmod2 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {t : ℚ}
    (ht : padicNorm p t ≤ 1) : w (t : F) ≤ 1 := by
  rw [complex_sign_to_zmod2]
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg t) (by exact_mod_cast ht)

theorem padic_norm_pow_lt_one (complex_sign_to_zmod2 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n)
    (hn : n ≠ 0) {t : ℚ}
    (ht : padicNorm p t < 1) : w (t : F) < 1 := by
  rw [complex_sign_to_zmod2]
  exact pow_lt_one₀ (by exact_mod_cast padicNorm.nonneg t) (by exact_mod_cast ht) hn

end valuation_transfer_main

end multivariate_polynomial_homogeneous.valuation_radical_condition.padic_norm_integrality
