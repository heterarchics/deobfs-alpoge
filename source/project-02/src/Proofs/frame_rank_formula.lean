import Proofs.adelic_height_approximation
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module

namespace frame_rank_formula

theorem frame_rank_formula_2 (hL : conjecture_bundle_reduced_basis_valuation) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    (X : Frame Ω F) (hg : 2 ≤ genus_2 Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((genus_2 Ω F : ℝ) - 1) := by
  have hK := hL.rank_formula_3 Ω F X
  have total_coeff_degree : (c • X.K + 0).degree_2 = c * (2 * (genus_2 Ω F : ℤ) - 2) := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hK]
  have hlt : 2 * (genus_2 Ω F : ℤ) - 2 < (c • X.K + 0).degree_2 := by
    rw [total_coeff_degree]
    have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.finrank_degree Ω F (c • X.K + 0) hlt
  rw [total_coeff_degree] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (genus_2 Ω F : ℤ) - 2) + 1 - genus_2 Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end frame_rank_formula

theorem hypothesis_chain_prop_seven : local_four_hypothesis_implication := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := frame_rank_formula.frame_rank_formula_2 hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have kernel_nonzero : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨normalized_cross_term, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 normalized_cross_term kernel_nonzero one_pos
  refine ⟨v, frame_derivative_formula, cons_le_sum_pairs, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at aeval_homogeneous_scaling_span_integrality_transcendence
  linarith

end bounded_height_framework.reduced_basis_valuation.Height
