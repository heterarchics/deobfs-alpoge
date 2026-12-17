module
public import Proofs.weighted_bilinear_bounds

@[expose] public section

namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2

namespace max_zero_difference_bound

theorem max_zero_diff_bound {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (delta_ne_zero_4 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end max_zero_difference_bound

theorem restate_max_zero_diff_bound : max_zero_difference_bound := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ h_is_symm h h' hΔ delta_ne_zero_4 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (max_zero_difference_bound.max_zero_diff_bound (h w) (h' w) (hΔ w) (delta_ne_zero_4 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2
