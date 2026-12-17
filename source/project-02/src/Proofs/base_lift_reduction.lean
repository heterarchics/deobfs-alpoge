import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem base_and_condition_implies_reduction : base_and_condition_implies_result := by
  intro hB hG L Ω _ _ _ t ht Y _ _ ν U f S hν
  obtain ⟨hgA, h_sum_bound_7⟩ := hG L Ω t ht Y S
  set W : Submodule Ω Y := Submodule.span Ω (S : Set Y) with hW
  let μ : ring_hom_data L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ norm_closure b.1 (S : Set Y) p.2
  have hμA : admissible_norm μ (U.prod W) :=
    ((hB.2.degree L Ω t ht Y Y Y).prod ν (fun b => norm_closure b.1 (S : Set Y)) U W hν hgA).1
  let g : Y × Y →ₗ[Ω] Y := f.coprod LinearMap.id
  have hg : ∀ p : Y × Y, g p = f p.1 + p.2 := fun p => by simp [g]
  have h_coeff_bounded := ((hB.2.degree L Ω t ht (Y × Y) Y Y).derivation_quotient_well_defined_derivation_quotient_extension μ g (U.prod W) hμA).1
  have h_nonneg_7 : ∀ b, ν b 0 = 0 := by
    intro b
    obtain ⟨r, e, -, hon⟩ := hν.1 b
    have h := hon (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, map_zero] at h
    rw [h]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)
  have hg0 : ∀ b : ring_hom_data L t, norm_closure b.1 (S : Set Y) 0 ≤ 0 := fun b =>
    (h_sum_bound_7 b 0 W.zero_mem 0).2 ⟨0, by simp, by simp⟩
  have hle : ∀ b (p : Y × Y), p ∈ U.prod W → derivation_quotient_rule_derivation_quotient_extension (μ b) g (U.prod W) (g p) ≤ μ b p :=
    fun b p hp => csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl, rfl⟩
  refine ⟨fun b => derivation_quotient_rule_derivation_quotient_extension (μ b) g (U.prod W), (U.prod W).map g, h_coeff_bounded, ?_, ?_, ?_⟩
  · intro φ hφ
    have hp : ((φ, 0) : Y × Y) ∈ U.prod W := Submodule.mem_prod.2 ⟨hφ, W.zero_mem⟩
    have hgp : g (φ, 0) = f φ := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    exact this.trans (sup_le le_rfl ((hg0 b).trans (by positivity)))
  · intro s hs
    have hp : ((0, s) : Y × Y) ∈ U.prod W :=
      Submodule.mem_prod.2 ⟨U.zero_mem, Submodule.subset_span hs⟩
    have hgp : g (0, s) = s := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    refine this.trans (sup_le (by rw [h_nonneg_7]; positivity) ?_)
    refine (h_sum_bound_7 b s (Submodule.subset_span hs) 1).2 ⟨fun s' => if s' = s then 1 else 0, ?_, ?_⟩
    · intro s' _
      dsimp only
      split_ifs <;> simp
    · have hs' : s ∈ S := hs
      simp [ite_smul, hs']
  · intro b ψ hψ h1
    have h_det_bound_2 : has_orthogonal_basis b.1 (μ b) (U.prod W) := hμA.1 b
    obtain ⟨v, frame_derivative_formula, coeff_eval_eq, hq⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).valuation_preserved_2 (μ b) g (U.prod W) h_det_bound_2).2 ψ hψ
    have hv1 : μ b v ≤ 1 := by rw [hq]; exact h1
    obtain ⟨h_one_le_nu, hga⟩ := sup_le_iff.1 hv1
    obtain ⟨hvU, h_t_sub⟩ := Submodule.mem_prod.1 frame_derivative_formula
    obtain ⟨c, hc, hcs⟩ := (h_sum_bound_7 b v.2 h_t_sub 1).1 hga
    exact ⟨v.1, hvU, h_one_le_nu, c, hc, by rw [← coeff_eval_eq, hg, hcs]⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
