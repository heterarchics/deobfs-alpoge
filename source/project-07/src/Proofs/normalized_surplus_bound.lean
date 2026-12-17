module
public import Proofs.weighted_bilinear_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2

namespace normalized_surplus_bounds

variable {W A I : Type} [Fintype W] (wt : W → ℝ) (L : A → I → W → ℝ) (μ : I → W → ℝ) (c R : A → W → ℝ)
  (m : A → ℝ)


def normalized_surplus (a : A) (i : I) (w : W) : ℝ := (R a w - c a w) / m a - (L a i w - μ i w)

omit [Fintype W] in
theorem normalized_surplus_nonneg {a : A} {i : I} {w : W} (hm : 0 < m a) (h : c a w + m a * (L a i w - μ i w) ≤ R a w) :
    0 ≤ normalized_surplus L μ c R m a i w := by
  unfold normalized_surplus
  rw [sub_nonneg, le_div_iff₀ hm]
  linarith [mul_comm (m a) (L a i w - μ i w)]

theorem weighted_sum_identity_normalized_surplus_bounds (a : A) (i : I) (hc : ∑ w, wt w * c a w = 0) (hL : ∑ w, wt w * L a i w = 0) :
    ∑ w, wt w * normalized_surplus L μ c R m a i w = (∑ w, wt w * R a w) / m a + ∑ w, wt w * μ i w := by
  have existence_special_eigenvector : ∀ w, wt w * normalized_surplus L μ c R m a i w =
      (m a)⁻¹ * (wt w * R a w) - (m a)⁻¹ * (wt w * c a w) - wt w * L a i w + wt w * μ i w := by
    intro w
    unfold normalized_surplus
    ring
  rw [Finset.sum_congr rfl (fun w _ => existence_special_eigenvector w)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hc, hL]
  ring

end normalized_surplus_bounds

open normalized_surplus_bounds in
theorem main_theorem_12 : normalized_surplus_bounds := by
  intro W A I _ _ _ wt L μ c R m hwt hm hc hL h a a₀ i o
  have existence_special_eigenvector : ∀ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w) ≤
      wt w * normalized_surplus L μ c R m a o w + wt w * normalized_surplus L μ c R m a₀ i w := by
    intro w
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hwt w)
    have h1 := normalized_surplus_nonneg L μ c R m (hm a) (h a o w)
    have h2 := normalized_surplus_nonneg L μ c R m (hm a₀) (h a₀ i w)
    have h3 := normalized_surplus_nonneg L μ c R m (hm a) (h a i w)
    have h4 := normalized_surplus_nonneg L μ c R m (hm a₀) (h a₀ o w)
    refine max_le (add_nonneg h1 h2) ?_
    unfold normalized_surplus at h1 h2 h3 h4 ⊢
    linarith
  calc ∑ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w)
      ≤ ∑ w, (wt w * normalized_surplus L μ c R m a o w + wt w * normalized_surplus L μ c R m a₀ i w) :=
        Finset.sum_le_sum fun w _ => existence_special_eigenvector w
    _ = (∑ w, wt w * R a w) / m a + (∑ w, wt w * R a₀ w) / m a₀ + ∑ w, wt w * μ i w +
          ∑ w, wt w * μ o w := by
        rw [Finset.sum_add_distrib, weighted_sum_identity_normalized_surplus_bounds wt L μ c R m a o (hc a) (hL a o),
          weighted_sum_identity_normalized_surplus_bounds wt L μ c R m a₀ i (hc a₀) (hL a₀ i)]
        ring

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2
