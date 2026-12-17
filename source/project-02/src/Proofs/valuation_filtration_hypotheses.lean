import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

theorem main_result_hypotheses_for_up_minus : up_minus_formula_conditional := by
  intro cl hK hC hS hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β a hT hβ group_action_jet_smoothness huniq
  have K := hK L Ω F b S V hb hV
  have cover_data_lift_frame_transfer := hC L Ω F b S V hb hV f hT.full
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have first : ∀ β', V.affine_line_cover_data Ω f β β' → S.index_degree β' = V.lift_to_pair_construction Ω β' (X.x - algebraMap Ω F a) - 1 := by
    intro γ hγ
    obtain ⟨π, hπ, hz⟩ := hT.vert γ.1
    have hr : algebraMap Ω F (π.2 - π.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 hπ).2.2.symm
    obtain ⟨c, hc⟩ := K.scale γ.1 _ ht
    have e : c • (X.x - algebraMap Ω F a) = (c * (π.2 - π.1)) • V.z γ.1 + algebraMap Ω F (c * (π.1 - a)) := by
      rw [hz, affine_ratio_map]
      simp only [Algebra.smul_def, map_mul]
      field_simp
      simp only [map_sub]
      ring
    have kernel_nonzero := group_action_jet_smoothness γ hγ
    rw [K.eq_adjoined_ideal_of_homogeneous_agreement γ _ c hc, e] at kernel_nonzero ⊢
    rw [e] at hc
    generalize c * (π.2 - π.1) = u at hc kernel_nonzero
    generalize c * (π.1 - a) = w at hc kernel_nonzero
    have huw : b u ≤ 1 ∧ b w ≤ 1 := by
      by_cases hu : u = 0
      · rw [hu, zero_smul, zero_add, hV.ext] at hc
        simp [hu, hc]
      · have e' : u • V.z γ.1 + algebraMap Ω F w = u • (V.z γ.1 - algebraMap Ω F (-(w / u))) := by
          have : algebraMap Ω F u ≠ 0 := by simpa using hu
          simp only [Algebra.smul_def, map_neg, map_div₀]
          field_simp
          ring
        have hbu : b u ≠ 0 := by simpa using hu
        rw [e', K.smul, (K.valuation_subring_condition γ.1 _).2, Valuation.map_neg, map_div₀, mul_max_of_nonneg _ _ zero_le, mul_one,
          mul_div_cancel₀ _ hbu] at hc
        exact max_le_iff.1 hc.le
    obtain ⟨u', hu'⟩ := hb.residue _ huw.1
    obtain ⟨w', hw'⟩ := hb.residue _ huw.2
    have h1 := (hV.frame γ.1).1
    rw [hV.cast_zmod_add _ _ _ (by rw [K.smul]; exact mul_le_one' huw.1 h1) (by rw [hV.ext]; exact huw.2),
      K.valuation_smul_module _ _ _ _ hu' h1, K.const _ _ _ hw', (hV.frame γ.1).2] at kernel_nonzero ⊢
    refine (hD L _ (S.X γ.1) γ.2).2.2 u' w' (fun h => kernel_nonzero ?_) kernel_nonzero
    rw [h, zero_smul, zero_add]
    by_cases hw : w' = 0
    · rw [hw, map_zero, γ.2.valuation_alt_zero_maps_to_zero]
    · exact cl.trivial_on_base _ _ _ _ hw
  refine ⟨first, ?_⟩
  have slope := hS L Ω F b S V hb hV f β _ hT.full hβ ht
  have fin := valuation_finitely_supported cl (V.height_function_structure_valuation_module_main_theorems b f β) ht
  have up : ∀ y, V.height_function_structure_valuation_module_main_theorems b f β y → y.to_fin_conversion (X.x - algebraMap Ω F a) = 0 → X.K y = 0 := fun y hy h0 => by
    by_contra kernel_nonzero
    have hreg : y.upper_tail_sup 0 X.x := by
      simpa using cl.multiplicative_to_additive_valuation _ _ y 0 _ _ (Or.inr h0.ge) (y.zero_algebraMap cl.trivial_on_base a)
    have := y.val_reduction_step cl hreg
    rw [huniq y hy hreg (hT.restricted_degree y hreg kernel_nonzero), y.iff_le_valuation ht] at this
    omega
  have e1 : fin.toFinset.filter (V.height_function_structure_valuation_module_main_theorems b f β) = fin.toFinset := Finset.filter_true_of_mem fun y hy => by
    simpa using (fin.mem_toFinset.1 hy).1
  have e2 : (cover_data_lift_frame_transfer.fin β).toFinset.filter (V.affine_line_cover_data Ω f β) = (cover_data_lift_frame_transfer.fin β).toFinset :=
    Finset.filter_true_of_mem fun y hy => (cover_data_lift_frame_transfer.fin β).mem_toFinset.1 hy
  rw [tsum_finite_support_eq_finset_sum _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, h'⟩,
    tsum_finite_support_eq_finset_sum (V.affine_line_cover_data Ω f β) _ _ fun y h _ => (cover_data_lift_frame_transfer.fin β).mem_toFinset.2 h, e1, e2] at slope
  rw [valuation_reduction_data_reduced_basis_valuation.up, valuation_reduction_data_reduced_basis_valuation.val_tendsto_inf, valuation_reduction_data_reduced_basis_valuation.count_in_set,
    tsum_finite_support_eq_finset_sum _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, fun h0 => h' (up y h h0)⟩,
    tsum_finite_support_eq_finset_sum (V.affine_line_cover_data Ω f β) _ _ fun y h _ => (cover_data_lift_frame_transfer.fin β).mem_toFinset.2 h, e1, e2,
    Set.ncard_eq_toFinset_card _ fin, Set.ncard_eq_toFinset_card _ (cover_data_lift_frame_transfer.fin β),
    Finset.sum_congr rfl fun γ hγ => first γ ((cover_data_lift_frame_transfer.fin β).mem_toFinset.1 hγ),
    Finset.sum_congr rfl (g := fun y => y.to_fin_conversion (X.x - algebraMap Ω F a) - 1) fun y hy => ?_]
  · simp only [Finset.sum_sub_distrib, slope, Finset.sum_const, nsmul_one]
    ring
  · have := (hD Ω F X y).2.2 1 (-a) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at this
    exact this (fin.mem_toFinset.1 hy).2

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
