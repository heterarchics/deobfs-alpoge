import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_property_implication_chain : local_prop_seven_hypothesis_implication := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, two_pow_le_ack_three⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, log_pow_nonneg]
    push_cast
    linarith
  obtain ⟨f, f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.degree_parity_cond E hE.pair_to_index A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (negative_part_smul hE.small.2.le (element_in_span_localization_main_results ((membership_characterization_localization_main_results ..).mp hφ).1)))
    (two_pow_le_ack_three φ hφ) g hg'
  convert construction_additive (span_monotone_localization_main_results (fun _ h => element_in_span_localization_main_results (Set.mem_union_left (cross_product_finset A (bounded_degree_set X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (negative_part_smul (μ1 2) (span_monotone_localization_main_results (fun _ h => element_in_span_localization_main_results (Set.mem_union_right _ h)) parametric_hypotheses_imply_cardinality_bound)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end bounded_height_framework.scheme_height_bounds.Loc
