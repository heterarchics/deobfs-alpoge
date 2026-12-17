module
public import Proofs.period_pair_construction

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

theorem period_pair_lattice_determines_G {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem period_pair_omega1_nonzero_valuation_height_bounds_5 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem period_pair_omega2_nonzero_valuation_height_bounds_5_3 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem period_pair_ratio_nonreal_valuation_height_bounds_5 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro hasFDeriv_im_of_hasDerivAt
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := period_pair_omega1_nonzero_valuation_height_bounds_5 L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hasFDeriv_im_of_hasDerivAt]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem period_pair_normalized_form (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (period_pair_of_upper_half_plane τ μ hμ).lattice := by
  have h1 := period_pair_omega1_nonzero_valuation_height_bounds_5 L
  have h2 := period_pair_omega2_nonzero_valuation_height_bounds_5_3 L
  rcases lt_or_gt_of_ne (period_pair_ratio_nonreal_valuation_height_bounds_5 L) with hasFDeriv_im_of_hasDerivAt | hasFDeriv_im_of_hasDerivAt
  · have continuous_dom_restrict : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos hasFDeriv_im_of_hasDerivAt (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) continuous_dom_restrict, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, period_pair_of_upper_half_plane, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) hasFDeriv_im_of_hasDerivAt, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, period_pair_of_upper_half_plane, mul_div_cancel₀ _ h1]

end valuation_height_bounds_4
