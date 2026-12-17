module
public import Proofs.weighted_bilinear_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds

namespace weighted_sum_inequality_2

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings {W : Type} [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hle : ∀ w, h w ≤ n * μ w + η * n * ν w + r w) :
    ∑ w, wt w * h w ≤
      n * ∑ w, wt w * μ w + η * n * ∑ w, wt w * ν w + ∑ w, wt w * r w := by
  calc ∑ w, wt w * h w ≤ ∑ w, wt w * (n * μ w + η * n * ν w + r w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hwt w)
    _ = ∑ w, (n * (wt w * μ w) + η * n * (wt w * ν w) + wt w * r w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end weighted_sum_inequality_2

theorem main_result_75 : weighted_sum_inequality_2 := by
  intro W _ wt h μ ν r n η hn hwt hh hle
  have key := weighted_sum_inequality_2.norm_finset_sum_le_padic_norm_bounds_and_embeddings wt h μ ν r n η hwt hle
  rw [hh] at key
  have log_height_division_bound : -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n =
      (-(η * n * ∑ w, wt w * ν w) - ∑ w, wt w * r w) / n := by
    field_simp
  rw [log_height_division_bound, div_le_iff₀ hn]
  linarith

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds
