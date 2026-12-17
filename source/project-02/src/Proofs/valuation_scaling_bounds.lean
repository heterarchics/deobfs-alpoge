import Proofs.integral_point_characterization

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S} {β : S.dependent_pair_type}

theorem exists_scaling_max_valuation_eq_one {d e t : Ω} (hd : d ≠ 0) (ht : b t ≤ b e) :
    ∃ s : Ω, s ≠ 0 ∧ max (b (s * d)) (b (s * e)) = 1 ∧ b (s * t) ≤ 1 := by
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hd
  by_cases h : b d ≤ b e
  · have hbe : b e ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure) h)
    have he : e ≠ 0 := (Valuation.ne_zero_iff b).1 hbe
    refine ⟨e⁻¹, inv_ne_zero he, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbe]
      exact max_eq_right (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact h)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact ht
  · rw [not_le] at h
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
      exact max_eq_left (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure), mul_one]; exact h.le)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure), mul_one]; exact ht.trans h.le

theorem valuation_linear_combination_formula {w : Valuation F ℝ≥0} {z : F} (hz : ∀ c, w (algebraMap Ω F c) = b c ∧
    w (z - algebraMap Ω F c) = max 1 (b c)) {u e : Ω} (hu : u ≠ 0) :
    w (algebraMap Ω F u * z + algebraMap Ω F e) = max (b u) (b e) := by
  have hbu : b u ≠ 0 := (Valuation.ne_zero_iff b).2 hu
  have h1 : algebraMap Ω F u * z + algebraMap Ω F e = algebraMap Ω F u * (z - algebraMap Ω F (-(e / u))) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [h1, map_mul, (hz u).1, (hz _).2, mul_max_of_nonneg _ _ zero_le, mul_one, Valuation.map_neg,
    map_div₀, mul_div_cancel₀ _ hbu]

theorem inverse_element_valuation_bound (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {z : F}
    (hz : ∀ c, V.v β.1 (algebraMap Ω F c) = b c ∧ V.v β.1 (z - algebraMap Ω F c) = max 1 (b c))
    (hX : ¬V.is_wth_power_form z β) {u e : Ω} (hu : u ≠ 0) (h_u_fourth_bound : max (b u) (b e) = 1) :
    V.v β.1 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ ≤ 1 ∧
      V.is_wth_power_form (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ β := by
  set w := algebraMap Ω F u * z + algebraMap Ω F e with hw
  have hw1 : V.v β.1 w = 1 := by rw [hw, valuation_linear_combination_formula hz hu, h_u_fourth_bound]
  have coordinate_satisfies_H : V.v β.1 z = 1 := by simpa using (hz 0).2
  by_cases hu1 : b u < 1
  · have he : b e = 1 := by
      rcases max_choice (b u) (b e) with h | h <;> rw [h] at h_u_fourth_bound
      · exact absurd h_u_fourth_bound (ne_of_lt hu1)
      · exact h_u_fourth_bound
    have ht : V.divisibility_at_point β (algebraMap Ω F u * z) :=
      integral_lt_one_implies_integral_point hV (by rw [map_mul, hV.ext, coordinate_satisfies_H, mul_one]; exact hu1)
    have hreg : V.v β.1 w ≤ 1 ∧ V.is_wth_power_form w β :=
      germ_approx_add hC hV ⟨ht.1, integral_point_implies_bounded ht⟩ (algebra_map_integral_point_conditions hC hb hV he.le)
    refine (size_bound_inv hC hV hreg fun hvw => ?_).2.2
    have h2 := integral_point_sub hC hV hvw ht
    rw [hw, add_sub_cancel_left, algebra_map_integral_iff hC hb hV] at h2
    exact absurd he (ne_of_lt h2)
  · have hu' : b u = 1 := le_antisymm (h_u_fourth_bound ▸ le_max_left _ _) (not_lt.1 hu1)
    have hnr : ¬V.is_wth_power_form w β := by
      intro hr
      apply hX
      have hz' : z = algebraMap Ω F u⁻¹ * (w + algebraMap Ω F (-e)) := by
        rw [hw, map_neg, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      have hbe : b (-e) ≤ 1 := by rw [Valuation.map_neg]; exact h_u_fourth_bound ▸ le_max_right _ _
      rw [hz']
      exact (size_bound_mul hC hV (algebra_map_integral_point_conditions hC hb hV (by rw [map_inv₀, hu', inv_one]))
        (germ_approx_add hC hV ⟨hw1.le, hr⟩ (algebra_map_integral_point_conditions hC hb hV hbe))).2
    have h := valuation_eq_one_implies_gt hC hV hw1 hnr
    exact ⟨h.1, integral_point_implies_bounded h⟩

theorem main_result_117 : off_diagonal_valuation_transfer_hypotheses := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV x B p β hp π₀ hπ₀ hzx hX π hπ
  have hK' := hK L Ω F b S V hb hV
  obtain ⟨ha, ha', kernel_nonzero⟩ := Finset.mem_offDiag.1 hπ₀
  have hd : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm kernel_nonzero)
  have hz := hK'.valuation_subring_condition β.1
  have h_xc_apply : ¬V.is_wth_power_form (V.z β.1) β := by
    unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form; rw [(hV.frame β.1).2]; exact hX
  have ht : b (π.2 - π.1) ≤ b (π₀.1 - p π) := by
    rw [Valuation.map_sub_swap b π₀.1]; exact hp.off π hπ π₀.1 ha
  obtain ⟨s, hs, hmax, hst⟩ := exists_scaling_max_valuation_eq_one (b := b) hd ht
  have theorem_aux : s * (π₀.2 - π₀.1) ≠ 0 := mul_ne_zero hs hd
  have hx : x = algebraMap Ω F (π₀.2 - π₀.1) * V.z β.1 + algebraMap Ω F π₀.1 := by
    rw [hzx, affine_ratio_map, mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 hd), sub_add_cancel]
  have hpr : cross_ratio_term x p π = algebraMap Ω F (s * (π.2 - π.1)) *
      (algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)))⁻¹ := by
    have hs' : algebraMap Ω F s ≠ 0 := (_root_.map_ne_zero _).2 hs
    have h1 : algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)) =
        algebraMap Ω F s * (x - algebraMap Ω F (p π)) := by
      rw [hx]; simp only [map_mul, map_sub]; ring
    rw [h1, cross_ratio_term, map_mul, mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (algebraMap Ω F s),
      mul_comm _ (algebraMap Ω F s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  rw [valuation_reduction_data_reduced_basis_valuation.is_wth_power_form, hpr]
  exact (size_bound_mul hC hV (algebra_map_integral_point_conditions hC hb hV hst) (inverse_element_valuation_bound hC hb hV hz h_xc_apply theorem_aux hmax)).2

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
