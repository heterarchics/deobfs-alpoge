module
public import Proofs.height_one_galois_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma withzero_unzero_toadd_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem abs_norm_log_positive (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem finite_place_log_formula_valuation_height_bounds_5 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(valuation_log_at v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have boolean_component_weight : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow, Real.log_zpow,
    withzero_unzero_toadd_eq_log, valuation_log_at, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem finite_place_log_plus_formula (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(valuation_log_at v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [finite_place_log_formula_valuation_height_bounds_5 hx v,
      max_mul_of_nonneg _ _ (abs_norm_log_positive v).le, zero_mul]

theorem finite_place_sum_via_height_one_spectrum (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end valuation_height_bounds_4
