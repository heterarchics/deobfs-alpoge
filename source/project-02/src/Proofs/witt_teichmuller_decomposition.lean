import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem witt_unit_decomposition_bundle_valuation_implication_chain_3 : prop_full_chain_to := by
  intro G h_intro_8 h_cond_3 h_span_ideal L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have hV := hM.tocompatible_valuation_axioms
  have g1 := fun i => ((h_intro_8 L Ω F t hB X b).2 S M.tovaluation_reduction_data_reduced_basis_valuation hV i).2.1
  obtain ⟨coeff_in_ring_if_nonzero, nat_cast_le_X_pow, h_nat_cast_le, -⟩ := h_cond_3 L Ω F t hB X b S M hM β
  obtain ⟨thue_siegel_alternative_with_bad_reduction, thue_siegel_alternative_with_valuation_exponents, -⟩ := h_span_ideal L Ω F t hB X b S M hM β
  obtain ⟨h_x_ne_zero, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz h_nat_cast_le
  have regular_det_of_regular_p : ∀ x, M.Over x β → x.upper_tail_sup 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.dependent_pair_type) (e : Ω), M.v γ.1 u = 1 → γ.2.upper_tail_sup 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.tovaluation_reduction_data_reduced_basis_valuation.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have l_ne_one : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.red_sub h1.le hle, hV.red_algebraMap_omega (b.b_algebraMap_le_one l) hl, map_sub, map_one]
        ring
      have poly_f : γ.2.upper_tail_sup 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.multiplicative_to_additive_valuation _ _ _ _ _ _ (γ.2.zero_algebraMap hC.trivial_on_base _) (γ.2.val_mono_valuation_algebraic_properties_3 zero_le_one h2)
      have r1 := γ.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        l_ne_one (r1 ▸ (γ.2.val_eq_zero_iff_nonunit hC poly_f).mpr (.inl h))
      have real_inequality_convexity := (hV.red_ne_zero_iff_val_eq_one (hV.v_sub_le_one h1.le hle)).mpr r2
      exact ⟨nz real_inequality_convexity, (hV.order_unit_valuation hC hR _ real_inequality_convexity).trans ((γ.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC r2 poly_f).mp (r1 ▸ l_ne_one)), fun _ => real_inequality_convexity⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.valuation_of_perturbation_eq hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.order_algebra_map_zero hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.H_dominates_image β).1 u = 1 ∧ (S.H_dominates_image β).2.upper_tail_sup 1 (M.red (S.H_dominates_image β).1 u - 1) := by
    by_cases hβ : β ∈ S.count_in_N
    swap
    · rw [S.not_mem_ramification_iff_fixed.mp hβ]
      exact ⟨hu1, hu2⟩
    have j_invariant_formula : M.tovaluation_reduction_data_reduced_basis_valuation.o Ω β.1 β.2 (M.par β) = 1 := (hV.order_unit_valuation hC hR _ h_nat_cast_le).trans hx1
    have growth_bound_member : M.tovaluation_reduction_data_reduced_basis_valuation.o Ω (S.H_dominates_image β).1 (S.H_dominates_image β).2 (M.par β) = -1 := by
      have := hM.fiber_weight_equals_sum hC hR g1 β hx0
      rw [(M.multiplicity_eq_zero_iff hC hx0 h_x_ne_zero.1).mpr (thue_siegel_alternative_with_valuation_exponents hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.upper_tail_sup 0 a) → M.v β.1 a = 1 → M.tovaluation_reduction_data_reduced_basis_valuation.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.H_dominates_image β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.H_dominates_image β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have valuation_subalgebra_aeval := (hV.red_ne_zero_iff_val_eq_one h2.le).mp h2
      rw [hV.order_unit_valuation hC hR _ h2] at h3
      have e0 : β.2.to_fin_conversion (M.red β.1 a ^ N) = 0 := by rw [β.2.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio valuation_subalgebra_aeval, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.cast_zmod_add _ _ _ hp.le h_nat_cast_le.le, hV.red_pow_nat h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio, hx1] at e0
        exact one_ne_zero e0
      have eval_one_neg_three_sum_twelve := (hV.red_ne_zero_iff_val_eq_one (hV.v_add_le_one hp.le h_nat_cast_le.le)).mpr e2
      have eval_one_plus_three_sum_twelve := hM.fiber_weight_equals_sum hC hR g1 β (nz eval_one_neg_three_sum_twelve)
      rw [if_pos hβ, hV.order_unit_valuation hC hR _ eval_one_neg_three_sum_twelve, e1, β.2.valuation_of_sum_dominated hC (pow_ne_zero _ valuation_subalgebra_aeval) (by omega), e0,
        hV.valuation_of_perturbation_eq hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), growth_bound_member] at eval_one_plus_three_sum_twelve
      have eval_zero_neg_poly_eq_t_minus_three_sq := M.multiplicity_nonneg hC (nz eval_one_neg_three_sum_twelve) fun x hx =>
        hC.multiplicative_to_additive_valuation _ _ _ _ _ _ (x.place_vanishes_at_power hC (h1 x hx) N) (h_x_ne_zero.1 x hx)
      omega
    have ou : M.tovaluation_reduction_data_reduced_basis_valuation.o Ω β.1 β.2 u = 0 := (hV.order_unit_valuation hC hR _ hu1).trans (β.2.principal_congruent_one_implies_val_zero hC hu2)
    have v2 : M.v (S.H_dominates_image β).1 u = 1 := by
      have h1 := A u regular_det_of_regular_p hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.integral_inv_of_unit_residue hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.order_inverse_negation hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have three_le_two_pow_I1 := hM.fiber_weight_equals_sum hC hR g1 β hu
    rw [(M.multiplicity_eq_zero_iff hC hu regular_det_of_regular_p).mpr hu0, if_pos hβ, ou, zero_add, hV.order_unit_valuation hC hR _ v2] at three_le_two_pow_I1
    have s1 := (S.H_dominates_image β).2.val_reduction_step hC (a := M.red (S.H_dominates_image β).1 u) (.inr three_le_two_pow_I1.le)
    generalize (S.H_dominates_image β).2.val (M.red (S.H_dominates_image β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.b_algebraMap_ne_zero (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.b_algebraMap_le_one l)
    have hle := (hV.ext (S.H_dominates_image β).1 _).le.trans (b.b_algebraMap_le_one l)
    rw [← hV.extend_valuation_algebra_map, ← hV.red_sub v2.le hle] at s1
    have upper_tail_sup_7 : ∀ x, M.Over x β → x.upper_tail_sup 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (regular_det_of_regular_p x hx) (x.zero_algebraMap hC.trivial_on_base _)
    have a3 := le_antisymm (hV.v_sub_le_one v2.le hle) (A _ upper_tail_sup_7 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have a_le_t_minus_invR_times_J_with_Q := hM.fiber_weight_equals_sum hC hR g1 β a0
    have ackermann_bound_by_A := s1.resolve_left ((hV.red_ne_zero_iff_val_eq_one a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.order_unit_valuation hC hR _ a3] at a_le_t_minus_invR_times_J_with_Q
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.to_fin_conversion a ≠ 0 := by
      by_contra h
      have := (M.multiplicity_eq_zero_iff hC a0 upper_tail_sup_7).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, double_poly_map⟩ := coeff_in_ring_if_nonzero y hy
    obtain ⟨d1, d2, d3⟩ := thue_siegel_alternative_with_bad_reduction _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, h_nat_cast_le, d1]; simp) (by
        rw [hV.order_multiplicative_valuation_order_reduction hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.order_multiplicative_valuation_order_reduction hC hR (g1 _) _ a0 hx0,
          hV.order_inverse_negation hC hR (g1 _) _ d0, hV.order_unit_valuation hC hR _ d1, d2, hx1, a1, j_invariant_formula]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ x _ _ a0 hx0,
        x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio d0, thue_siegel_alternative_with_valuation_exponents hβ x hx]
      have poly_f := (upper_tail_sup_7 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := h_x_ne_zero.1 x hx
        have r2 := x.zero_algebraMap hC.trivial_on_base (y.val (M.par β))
        have real_inequality_convexity := (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC d0 (x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation r1 r2)).mp (by
          rw [x.val_subtraction hC r1 r2, x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, sub_ne_zero]
          exact fun h => hxy ((nat_cast_le_X_pow _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.H_dominates_image β) _ two.1 two.2 h).2.1
    have a3 := hM.fiber_weight_equals_sum hC hR g1 β a0
    have a_le_t_minus_invR_times_J_with_Q := M.valuation_le_multiplicity hC a0 (fun y hy => y.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (regular_det_of_regular_p y hy) (y.zero_algebraMap hC.trivial_on_base _)) hx
    have ackermann_bound_by_A := (x.val_reduction_step hC (regular_det_of_regular_p x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
