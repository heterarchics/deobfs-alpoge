module
public import Proofs.abc_conjecture_fermat

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private lemma delta_over_36_plus_5delta_positive {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma delta_over_36_plus_5delta_lt_one_fifth {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma bound_manipulation_lemma {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have ht : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ ht] at h
  · rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
    nlinarith

public theorem main_conjecture_B_implication : epsilon_approximation_implies_normalized_and_weierstrass_height_bounds := by
  intro h
  constructor
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (delta_over_36_plus_5delta_positive hδ) (delta_over_36_plus_5delta_lt_one_fifth hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C, fun F _ _ hF W hW => ?_⟩
    have hb := bound_manipulation_lemma hδ (hC F hF W hW)
    have hm := le_max_left (naive_height W) (ht (j_invariant_variant W) - log 1728)
    linarith
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (delta_over_36_plus_5delta_positive hδ) (delta_over_36_plus_5delta_lt_one_fifth hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C + log 1728, fun F _ _ hF W hW => ?_⟩
    have hb := bound_manipulation_lemma hδ (hC F hF W hW)
    have hm := le_max_right (naive_height W) (ht (j_invariant_variant W) - log 1728)
    linarith

end valuation_height_bounds_4
