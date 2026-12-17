module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_at_zero_is_zero_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) : local_deficiency v (0 : F) = 0 := by
  simp [local_deficiency]

private theorem abs_norm_positive_log (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem embedding_norm_eq_absNorm_pow (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-local_deficiency v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [local_deficiency, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem finite_place_embedding_log_formula (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  rw [embedding_norm_eq_absNorm_pow v hx, log_zpow]
  push_cast
  ring

private theorem finite_place_embedding_log_plus_formula (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    log⁺ ‖FinitePlace.embedding v x‖ =
      max (-(local_deficiency v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_at_zero_is_zero_valuation_height_bounds_5]
  rw [posLog, finite_place_embedding_log_formula v hx, max_mul_of_nonneg _ _ (abs_norm_positive_log v).le, zero_mul,
    max_comm, neg_mul]

private theorem finite_place_sum_via_height_one_spectrum (f : ℝ → ℝ) (x : F) :
    ∑ᶠ w : FinitePlace F, f (w x) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), f ‖FinitePlace.embedding v x‖ :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

private theorem sum_infinite_places_eq_sum_embeddings (g : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace F, w.mult * g w = ∑ σ : F →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem sum_log_finite_places_equals_neg_log_norm {x : F} (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, log (w x) = -log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← log_finprod fun w => FinitePlace.pos_iff.mpr hx, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  exact log_inv _

private theorem sum_log_infinite_embeddings_equals_log_norm {x : F} (hx : x ≠ 0) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne']
  simp only [log_pow, sum_infinite_places_eq_sum_embeddings fun w => log (w x), InfinitePlace.apply]

theorem height_decomposition_main_result : flat_valuation_identities := by
  intro F _ _ x
  refine ⟨?_, fun hx => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [valuation_at_zero_is_zero_valuation_height_bounds_5]
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v boolean_component_weight => ?_
    change ‖FinitePlace.embedding v x‖ ≠ 1
    rw [embedding_norm_eq_absNorm_pow v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
    exact boolean_component_weight
  · have h := sum_log_finite_places_equals_neg_log_norm hx
    rw [finite_place_sum_via_height_one_spectrum log x, finsum_congr fun v => finite_place_embedding_log_formula v hx,
      finsum_neg_distrib, neg_inj] at h
    rw [h, sum_log_infinite_embeddings_equals_log_norm hx]
  · rw [NumberField.logHeight₁_eq, finite_place_sum_via_height_one_spectrum posLog x,
      sum_infinite_places_eq_sum_embeddings fun w => log⁺ (w x), add_comm,
      finsum_congr (finite_place_embedding_log_plus_formula · x)]
    simp only [InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]

end valuation_height_bounds_4
