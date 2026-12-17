module
public import Proofs.vojta_height_conjectures
public import Proofs.sum_log_norms_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private theorem neg_one_le_log_two_under_hypothesis (F : Type) [Field F] [NumberField F] (hP : sum_log_norms_le_log_n) :
    normalized_varying_places_height (-1 : F) ≤ log 2 := by
  have h_set_eq_singleton : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F ((-1 : F) - 1) ≠ 1) ↔ ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro v
    have h1 : v.valuation F (-1 : F) = 1 := by simp
    have h2 : v.valuation F ((-1 : F) - 1) = v.valuation F (((2 : ℕ) : 𝓞 F) : F) := by
      rw [show (-1 : F) - 1 = -(((2 : ℕ) : 𝓞 F) : F) by simp; norm_num; rfl, Valuation.map_neg]
    rw [h2, h1]
    have hle := HeightOneSpectrum.valuation_le_one (K := F) v ((2 : ℕ) : 𝓞 F)
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    constructor
    · rintro (h | h)
      · exact absurd rfl h
      · exact lt_of_le_of_ne hle h
    · exact fun h => Or.inr h.ne
  have h := hP F 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h ⊢
  unfold normalized_varying_places_height
  convert h using 2
  refine finsum_congr fun v => ?_
  have := h_set_eq_singleton v
  simp only [Nat.cast_ofNat] at this
  rw [propext this]

theorem bounded_height_implies_bound_on_B : bounded_height_lower_bound := by
  intro F _ _ δ B hδ coprime_implies_result
  have h_measure_bound : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by push_cast; linear_combination -h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  have hh := coprime_implies_result (-1) h_measure_bound hne1
  have h_approx_bound_10 : ht (-1 : F) = 0 := by
    simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]
  have hn := neg_one_le_log_two_under_hypothesis F sum_log_norms_le_log_n_main
  rw [h_approx_bound_10] at hh
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have : 0 ≤ normalized_varying_places_height (-1 : F) + B := nonneg_of_mul_nonneg_right hh hpos
  linarith

end valuation_height_bounds_4
