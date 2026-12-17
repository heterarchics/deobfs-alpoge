import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_quotient_and_divisor_sum

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem sum_of_divisor_equals_degree {k K : Type} [Field k] [Field K] [Algebra k K] (D : divisor_data k K) :
    ∑ᶠ P, D P = D.degree_2 := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem valuation_of_quotient_valuation_quotient_and_divisor_sum {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S} (hK : V.main_prop_structure b) (β : S.dependent_pair_type)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.lift_to_pair_construction Ω β (a / g) = V.lift_to_pair_construction Ω β a - V.lift_to_pair_construction Ω β g := by
  have h1 : V.lift_to_pair_construction Ω β (1 : F) = 0 := by
    simpa using hK.has_valuation_shift_embedding β 1 one_ne_zero
  have h2 := hK.matrix_mul_2x2_entry β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.matrix_mul_2x2_entry β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end valuation_quotient_and_divisor_sum

theorem valuation_quotient_and_divisor_sum : main_theorem_part_e := by
  intro k ha_witness h_identity_fixes_period L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨h_comap_over, h_extra_hypothesis_2, h_last_hypothesis, -⟩ := h_identity_fixes_period L Ω F t ht X b S M hM G hG
  have hK : M.tovaluation_reduction_data_reduced_basis_valuation.main_prop_structure b.1 := k.to_fiber_data ht hM
  have hC := k.def_X
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.lift_to_pair_construction Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.lift_to_pair_construction Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = gauss_valuation_exponent M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.extend_valuation_zero i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.lift_to_pair_construction Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(property_closed_under_division L (M.red i (c • φ)) + gauss_valuation_on_field_extension M G i) := by
      funext P
      rw [valuation_quotient_and_divisor_sum.valuation_of_quotient_valuation_quotient_and_divisor_sum hK _ hφ (hG.ne _), hK.eq_adjoined_ideal_of_homogeneous_agreement ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        valuation_agrees_with hC.valuation_finite_support_3 hg, (h_extra_hypothesis_2 ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (property_closed_under_division L (M.red i (c • φ)) + gauss_valuation_on_field_extension M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, valuation_quotient_and_divisor_sum.sum_of_divisor_equals_degree, divisor_data.add_is_additive, hC.valuation_sep L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.dependent_pair_type,
      M.ef β (gauss_valuation_on_polynomials M G) + (if β ∈ S.count_in_N then M.ef (S.H_dominates_image β) (gauss_valuation_on_polynomials M G) else 0) =
      gauss_valuation_on_field_extension M G β.1 β.2 + (if β ∈ S.count_in_N then gauss_valuation_on_field_extension M G (S.H_dominates_image β).1 (S.H_dominates_image β).2 else 0) := by
    intro β
    rw [← M.over_sum_eq_components (gauss_valuation_on_polynomials M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), gauss_valuation_on_polynomials M G x = ∑ᶠ (x) (_ : M.Over x β), -x.to_fin_conversion (G β) :=
      finsum_congr fun x => finsum_congr fun hx => h_comap_over x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.ratio_mod_p ht hM β (hG.ne β), (h_extra_hypothesis_2 β).1, (h_extra_hypothesis_2 β).2.1]
    split_ifs <;> ring
  have one : (gauss_valuation_on_polynomials M G).degree_2 = ∑ i, gauss_valuation_exponent M G i := by
    set T : Finset S.dependent_pair_type := S.count_in_N ∪ (gauss_valuation_on_polynomials M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (gauss_valuation_on_field_extension M G i).support with hT
    have h1 : (gauss_valuation_on_polynomials M G).degree_2 = ∑ β ∈ T, M.ef β (gauss_valuation_on_polynomials M G) :=
      M.total_degree_eq_sum_components _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, gauss_valuation_exponent M G i = ∑ β ∈ T, gauss_valuation_on_field_extension M G β.1 β.2 :=
      S.sum_support_eq_finset_sum (gauss_valuation_on_field_extension M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.count_in_N ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => gauss_valuation_on_field_extension M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.count_in_N, M.ef β (gauss_valuation_on_polynomials M G) = ∑ β ∈ T \ S.count_in_N, gauss_valuation_on_field_extension M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.count_in_N, (M.ef β (gauss_valuation_on_polynomials M G) + M.ef (S.H_dominates_image β) (gauss_valuation_on_polynomials M G)) =
        ∑ β ∈ S.count_in_N, (gauss_valuation_on_field_extension M G β.1 β.2 + gauss_valuation_on_field_extension M G (S.H_dominates_image β).1 (S.H_dominates_image β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.sum_reindex_eq (fun β => M.ef β (gauss_valuation_on_polynomials M G)),
      S.sum_reindex_eq (fun β => gauss_valuation_on_field_extension M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i frame_derivative_formula
  have phi_bound : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at frame_derivative_formula
    exact h_last_hypothesis i frame_derivative_formula.symm
  rw [← (two φ phi_bound i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.dependent_pair_type := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.computable_with_exp_bound β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (h_extra_hypothesis_2 β).2.2.1]
    simp only [hβ]
    rw [frame_derivative_formula]
    exact div_self (h_last_hypothesis i)
  have group_action_jet_smoothness : M.lift_to_pair_construction Ω β (φ / G β) = β.2.to_fin_conversion (M.red β.1 (φ / G β)) := by
    have := hK.eq_adjoined_ideal_of_homogeneous_agreement β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (ha_witness L Ω F t ht X b S M hM).2 β
  have hreg : β.2.upper_tail_sup 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have kernel_nonzero : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.extend_valuation_zero β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.lift_to_pair_construction Ω β (φ / G β)
  rw [group_action_jet_smoothness]
  rcases hreg with h | h
  · exact absurd h kernel_nonzero
  · exact h

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
