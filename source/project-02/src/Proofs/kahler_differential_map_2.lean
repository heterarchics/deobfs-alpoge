import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem kaehler_differential_to_pi_map : prop_c_implication := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have hV := hM.tocompatible_valuation_axioms
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.red_ne_zero_iff_val_eq_one (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c → M.v (S.H_dominates_image β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.H_dominates_image β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.upper_tail_sup 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation ((hM.par β).1.1 x hx) (x.zero_algebraMap hC.trivial_on_base _)
  have sigma_tendsto_at_top : ∀ (γ : S.dependent_pair_type) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.upper_tail_sup 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.to_fin_conversion (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.upper_tail_sup 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.red_sub (map_one _).le h1, hV.red_one_eq_one, sub_sub_cancel_left]
      exact γ.2.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio h2
    rw [e]
    exact ⟨(hV.red_ne_zero_iff_val_eq_one (hV.v_sub_le_one (map_one _).le h1)).mpr (γ.2.principal_congruent_one_implies_nonzero hC h3),
      γ.2.principal_congruent_one_implies_val_zero hC h3⟩
  have haar_measure_def : ∀ β ξ (c : Ω), (β ∈ S.count_in_N → M.v (S.H_dominates_image β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.haar_measure_def β (M.par β - algebraMap Ω F ξ) = β.2.to_fin_conversion (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.count_in_N
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.H_dominates_image β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.val_smul_valuation_order_reduction, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := sigma_tendsto_at_top (S.H_dominates_image β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.extend_valuation_zero _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.not_mem_ramification_iff_fixed.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := sigma_tendsto_at_top β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.val_smul_valuation_order_reduction, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.cast_zmod_mul _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.red_algebraMap_omega (b.b_algebraMap_le_one l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.zero_algebraMap hC.trivial_on_base l) (.inr (hM.par β).2.1.ge))
    have h4 := haar_measure_def β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.valuation_le_multiplicity hC a0 (reg β _) hx
    have reduction_coordinate_height_dichotomy := (x.val_reduction_step hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.approx_condition_D b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.haar_measure_def β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.red_sub (v1 β).le h1.le, (hV.extend_valuation_zero _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.red_ne_zero_iff_val_eq_one (hV.v_sub_le_one (v1 β).le h1.le)).mpr (h2 ▸ (hV.red_ne_zero_iff_val_eq_one (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [haar_measure_def β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.approx_condition_D b.1 β (x.val (M.par β)) ∧
      x.to_fin_conversion (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.approx_condition_D b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.over_iff_conjugation_over.mpr hx
      have h1 := x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.valuation_le_multiplicity hC a0 (reg β _) hx)
      ((x.val_reduction_step hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.to_fin_conversion (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.multiplicity_eq_zero_iff hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have parameter_y_at_least_one := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra kernel_nonzero
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.valuation_finite_support_3 Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.to_fin_conversion (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.over_term_nonneg (reg β _) a0 z
    rw [← M.multiplicity_eq_sum_over_terms hC β a0, Finset.sum_pair kernel_nonzero, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.H_dominates_image β) c (by rwa [S.involution_is_identity, mul_comm])
    unfold reduction_problem_data.edge_length
    rw [h1, v2 β c hxy]
    exact ⟨(valuation_pos_iff_lt_one_reduced_basis_valuation ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
