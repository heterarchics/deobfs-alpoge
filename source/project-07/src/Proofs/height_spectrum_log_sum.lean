module
public import Proofs.embedding_sum_valuation
public import Proofs.finite_place_log_formula

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

private theorem log_finite_prod_eq_sum_log {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : log (∏ᶠ a, g a) = ∑ᶠ a, log (g a) := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs,
    finsum_eq_sum_of_support_subset (fun a ↦ log (g a)) (s := hg.toFinset) ?_]
  · exact log_prod fun a _ ↦ (hpos a).ne'
  · intro a ha
    apply hs
    intro h1
    exact ha (by simp [h1])

private theorem finite_prod_pos {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : 0 < ∏ᶠ a, g a := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs]
  exact Finset.prod_pos fun a _ ↦ hpos a

theorem height_one_spectrum_log_sum_valuation_height_bounds_5_3 {L : Type} [Field L] [NumberField L] {ρ : L} (hρ : ρ ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 L), (valuation_log_at v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : L →+* ℂ, log ‖σ ρ‖ := by
  have hinf : ∀ v : InfinitePlace L, 0 < v ρ := fun v ↦ v.pos_iff.mpr hρ
  have hfin : ∀ w : FinitePlace L, 0 < w ρ := fun w ↦ (w.pos_iff).mpr hρ
  have h := congrArg log (prod_abs_eq_one hρ)
  rw [log_one, log_mul (Finset.prod_pos fun v _ ↦ pow_pos (hinf v) _).ne'
    (finite_prod_pos (FinitePlace.hasFiniteMulSupport hρ) hfin).ne',
    log_prod fun v _ ↦ (pow_pos (hinf v) _).ne',
    log_finite_prod_eq_sum_log (FinitePlace.hasFiniteMulSupport hρ) hfin, finite_place_sum_via_height_one_spectrum] at h
  simp_rw [log_pow] at h
  rw [sum_embeddings_eq_sum_infinite_places_valuation_height_bounds_5 log ρ]
  have hf : ∑ᶠ v : HeightOneSpectrum (𝓞 L), log (FinitePlace.mk v ρ) =
      -∑ᶠ v : HeightOneSpectrum (𝓞 L), (valuation_log_at v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun v ↦ by rw [finite_place_log_formula_valuation_height_bounds_5 hρ v, neg_mul]
  rw [hf] at h
  linarith

end valuation_height_bounds_4
