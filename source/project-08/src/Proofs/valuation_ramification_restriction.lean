module
public import Proofs.local_height_estimates

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField

namespace spectrum_restriction_valuation

theorem height_one_spectrum_restriction_exists {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal :=
  ⟨⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩, rfl⟩

theorem valuation_eq_count_of_prime_factorization {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F)
    (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    local_deficiency w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * local_deficiency v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have he : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  rw [local_deficiency, local_deficiency, ← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L v w x, he,
    WithZero.log_pow, nsmul_eq_mul, mul_neg]

end spectrum_restriction_valuation

theorem valuation_scales_by_ramification_index_under_extension : spectrum_restriction_valuation := fun _ _ _ _ _ _ _ =>
  ⟨spectrum_restriction_valuation.height_one_spectrum_restriction_exists, spectrum_restriction_valuation.valuation_eq_count_of_prime_factorization⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
