import Proofs.eigenvalue_decomposition
import Proofs.frame_derivative_root
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset IntermediateField
open scoped NNReal Classical

namespace monotone_log_bound

theorem monotone_inverse_inequality {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : neg_log y ≤ neg_log x) : x ≤ y := by
  simp only [neg_log, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end monotone_log_bound

theorem combined_axioms_implication_holds : prop_implication_e_lattice_reduction_main := by
  intro hC hA hK L Ω _ _ _ t hb N b d moller_column_decomposition tower_degree_lower_bound w hw h_log_height_10
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr moller_column_decomposition) fun c => ⟨0, by rw [tower_degree_lower_bound c, map_zero]⟩).1
  obtain ⟨h_separation_3, π, -, -, h_card_option_le, -, h_level⟩ := (hA.mean L Ω t hb).nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have hu : 0 < b.stdBasis_x N := ((hA.mean L Ω t hb).pair_AD_satisfies N b).1
  have applied_result : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, tower_degree_lower_bound, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, applied_result⟩, D, Subtype.ext moller_column_decomposition⟩
  have h_etale_chart_2 : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have add_order_eq_n : P.to_fin_conversion w' = 1 := by
    have h1 := h_card_option_le b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, h_log_height_10] at h1
    have h2 : ((P.to_fin_conversion w' : ℝ) - 1) * b.stdBasis_x N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨frame_deriv_k, hKP⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P add_order_eq_n
  have d_w_ne_zero : d w ≠ 0 := fun h => frame_deriv_k (Subtype.ext (by rw [h_etale_chart_2]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨d_w_ne_zero, ?_, ?_⟩
  · have h1 := h_card_option_le b (X.D w')
    have h2 := h_level X rfl b
    rw [hP] at h1 h2
    rw [h_etale_chart_2] at h1
    rw [h1, defect_bound_expression, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.valuation_alt_zero_maps_to_zero] at add_order_eq_n
        exact absurd add_order_eq_n (by norm_num)
      · rw [h, hC.trivial_on_base L N.1 P c0 h0] at add_order_eq_n
        exact absurd add_order_eq_n (by norm_num)
    obtain ⟨arithmetic_expression_p_a_N, h_denominator_bound⟩ := hC.exists_derivation_unit L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.derivation_scaling_value L N.1 arithmetic_expression_p_a_N X.D w' h_denominator_bound) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have h_ratio_bound_7 : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have independent_on_Z : P.upper_tail_sup 0 c' := by
      have h1 := h_card_option_le b c'
      rw [hP] at h1
      have h2 : neg_log 1 ≤ neg_log (b.1 c) := valuation_antitone_reduced_basis_valuation_2 (hpos c hc0) hc1
      rw [valuation_one_eq_zero_reduced_basis_valuation] at h2
      change neg_log (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.to_fin_conversion c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : arithmetic_expression_p_a_N c' ∈ P.R := by
      have := (hC.h_derivation_coeff_formula L N.1 P w' (arithmetic_expression_p_a_N.restrictScalars ℤ) 0 add_order_eq_n fun c0 => by
        change arithmetic_expression_p_a_N (algebraMap L N.1 c0) = _
        rw [arithmetic_expression_p_a_N.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.valuation_ring_char L N.1 P c').2 independent_on_Z)
      change arithmetic_expression_p_a_N w' ∈ P.R
      rw [h_denominator_bound]; exact P.R.one_mem
    by_cases hz : arithmetic_expression_p_a_N c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← h_etale_chart_2 c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have h_finrank_ge_two := (hC.valuation_ring_char L N.1 P (arithmetic_expression_p_a_N c')).1 hmem
    rw [P.iff_le_valuation hz] at h_finrank_ge_two
    have mul_nonneg_result_3 : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero frame_deriv_k hz
    have hdc : d c ≠ 0 := fun h => mul_nonneg_result_3 (Subtype.ext (by rw [h_etale_chart_2]; exact h))
    apply monotone_log_bound.monotone_inverse_inequality (hpos _ hdc) (hpos _ d_w_ne_zero)
    have h1 := h_card_option_le b (X.D c')
    have h2 := h_card_option_le b (X.D w')
    rw [hP] at h1 h2
    rw [h_etale_chart_2] at h1 h2
    rw [h1, h2, hX, hC.valuation_log_index_multiplicative_height_valuation_decompositio L N.1 P _ _ frame_deriv_k hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.to_fin_conversion (arithmetic_expression_p_a_N c') : ℝ) := by exact_mod_cast h_finrank_ge_two
    nlinarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
