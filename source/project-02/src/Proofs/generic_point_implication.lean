import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem implies_main_structure_to_generic_point : cone_lift_transfer_2 := by
  intro G h_cond_3 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  obtain ⟨coeff_in_ring_if_nonzero, nat_cast_le_X_pow, h_nat_cast_le, -⟩ := h_cond_3 L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.approx_condition_D b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, h_nat_cast_le]; exact h.1), h_nat_cast_le]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.cast_zmod_eq_iff_dvd (A ξ h).le h_nat_cast_le.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (fun h => by simp [h] at h_nat_cast_le) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (coeff_in_ring_if_nonzero x hx).1.2 hβ
  let Z := (hC.valuation_finite_support_3 Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.to_fin_conversion a)
  have m1 : ∀ ξ ∈ m.support, M.approx_condition_D b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (coeff_in_ring_if_nonzero y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have double_poly_map : x.to_fin_conversion a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy kernel_nonzero => Finsupp.single_eq_of_ne fun h =>
        kernel_nonzero ((nat_cast_le_X_pow _ (coeff_in_ring_if_nonzero x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.to_fin_conversion (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio d1]
      congr 1
      split_ifs with h
      · rw [← h, (coeff_in_ring_if_nonzero x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.zero_algebraMap hC.trivial_on_base ξ
        rw [(x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC d1 (x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation r1 r2)).mp, mul_zero]
        rwa [x.val_subtraction hC r1 r2, x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, sub_ne_zero]
  refine ⟨double_poly_map, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, double_poly_map]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
