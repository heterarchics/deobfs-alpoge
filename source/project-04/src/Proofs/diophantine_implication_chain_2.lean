import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem parametric_inequality_bound_diophantine_height_inequalities {s d w p C B : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (hC : 1 ≤ C) (hB : 0 < B) (hw : 1024 * d ≤ w)
    (hw' : 4 * C * B ≤ w) (hp : 1 ≤ p) (h : s ≤ B * d * (1 + d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5) + 2 * p))) :
    120 * (2 * C * s) ≤ w ^ 7 * p := by
  have period_matrix_col0 : 1024 ≤ w := by linarith
  have derivation_integer_multiple : d ≤ w := by linarith
  have a : B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) ≤ s / 2 := by
    rw [show B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) = 4 * C * B * d ^ 4 / w ^ 5 * (s / 2) by
      field_simp; ring]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
    calc 4 * C * B * d ^ 4 ≤ w * w ^ 4 := by gcongr
      _ = _ := by ring
  have b : d * (1 + d ^ 2 * (2 * p)) ≤ w * (w ^ 2 * p + w ^ 2 * (2 * p)) := by
    gcongr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hp
  have c : s ≤ 6 * B * (w ^ 3 * p) := by nlinarith [mul_le_mul_of_nonneg_left b hB.le]
  calc 120 * (2 * C * s) ≤ 120 * (2 * C * (6 * B * (w ^ 3 * p))) := by gcongr
    _ = 360 * 1 * (4 * C * B) * (w ^ 3 * p) := by ring
    _ ≤ w * w ^ 2 * w * (w ^ 3 * p) := by
        gcongr
        · linarith
        · exact one_le_pow₀ (by linarith)
    _ = _ := by ring

theorem main_result_implication_chain_main_implication_chains : discriminant_log_bound_with_theta → ring_hom_row_transfer → size_preserving_reduction → cardinality_bound_main_main_implication_chains := by
  intro power_eight_le_two_pow hypotheses_implication_chain injective_derivative_and_divisibility_imply_size_preserving_reduction de C hde hC sup ⟨B, D, η, hB, hD, hη, sigma_tendsto_at_top⟩
  refine ⟨⌈B + 4 * C * D + η⁻¹⌉₊ + 1024, fun K _ _ f T i W hW h₀ log_height_upper_bound_height_bounds_and_monotonicity joint_filter sc_nnreal => ?_⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f ∅).1
  have n₁ : ⌈B + 4 * C * D + η⁻¹⌉₊ + 1024 ≤ W := (Nat.le_mul_of_pos_right _ d0).trans h₀
  have n₂ : 1024 * finrank ℚ K ≤ W := (Nat.mul_le_mul_right _ (by omega)).trans h₀
  have w₁ : B + 4 * C * D + η⁻¹ ≤ W := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have period_matrix_col0 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have p₁ : 0 < 4 * C * D := by positivity
  have p₂ : 0 < η⁻¹ := inv_pos.2 hη
  by_cases hc : B < T.card
  swap
  · have : T.card ≤ W := by exact_mod_cast (not_lt.1 hc).trans (show B ≤ (W : ℝ) by linarith)
    exact this.trans (Nat.le_self_pow (by norm_num) _)
  have b := sigma_tendsto_at_top K f ⟨T, hc, fun x hx => (joint_filter x hx).trans (by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hη ?_) (by linarith)
    exact le_trans (by linarith) (le_self_pow₀ period_matrix_col0 (by norm_num)))⟩
  have l := power_eight_le_two_pow K (W ^ 513) _ (by have : 0 ≤ size f := by linarith
                                                     positivity) sc_nnreal
  have k := parametric_inequality_bound_diophantine_height_inequalities (p := (W : ℝ) ^ 513) (w := W) d1 (by linarith : 0 ≤ size f) hC hD (by exact_mod_cast n₂) (by linarith)
    (one_le_pow₀ period_matrix_col0) (b.trans (by
      rw [Nat.cast_pow] at l
      gcongr))
  have nat_equiv_unit_finsupp : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have i0 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hW; omega
  obtain ⟨g, hg, m_theorem⟩ := (sup K f (2 * C * size f / finrank ℚ K) (by rw [nat_equiv_unit_finsupp]; nlinarith)).1 (i * 520) (by omega)
  have h_finset_exists : de ^ (i * 520) = W ^ 520 := by rw [pow_mul, ← hW]
  have := hypotheses_implication_chain K _ (de ^ (i * 520)) T.eraseNone (by rw [nat_equiv_unit_finsupp]; nlinarith)
    (by rw [nat_equiv_unit_finsupp, h_finset_exists, Nat.cast_pow]; exact k.trans (le_of_eq (by rw [← pow_add]))) ⟨g, hg, fun x hx => m_theorem x (by
      have a : fatou_component f ![x, 1] ≤ size f / W ^ 1000 := joint_filter (some x) (mem_eraseNone.1 hx)
      have a' : size f / (W : ℝ) ^ 1000 ≤ size f / W ^ 520 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ period_matrix_col0 (by norm_num))
      rw [Set.mem_ofPred_eq, nat_equiv_unit_finsupp, h_finset_exists, Nat.cast_pow]
      have a'' := (le_div_iff₀' (by positivity)).1 (a.trans a')
      nlinarith)⟩
  rw [h_finset_exists, ← pow_mul, card_eraseNone_eq_card_erase] at this
  have e := pred_card_le_card_erase (s := T) (a := none)
  have : 65 * W ^ (520 * 2) ≤ W ^ 1041 := by
    rw [pow_succ' W 1040]; exact Nat.mul_le_mul_right _ (by omega)
  omega

end height_comparison_framework.compatible_valuation_family_structure
