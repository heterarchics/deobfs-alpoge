import Proofs.valuation_root_characterization

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem main_implication_chain_4_valuation_chart_existence : valuation_sum_decomposition_implication := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have hV := hM.tocompatible_valuation_axioms
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.order_unfold hC hR _ hc, ← hV.order_unfold hC hR _ hc']
  have two := fun γ => root_element_characterization K.skel hβ h2 (γ := γ)
  have f1 := special_set_pair_structure.double_projection_first_component S β
  have f2 : S.tail_span β ∈ S.count_in_N := (special_set_pair_structure.fixed_or_in_special_set S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.H_dominates_image β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.unique_threshold_index (g1 i) ha
  have residual_vector := (hV.red_ne_zero_iff_val_eq_one he.le).mp he
  let Z := (hC.valuation_finite_support_3 Ω F a ha).toFinset
  let ι : valuation_subring_data_reduced_basis_valuation L (S.K i) ↪ S.dependent_pair_type := .sigmaMk (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) i
  let B₀ := (S.count_in_N ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (property_closed_under_division L (M.red i (e • a))).support
  have exponential_size_bound : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have product_le_exponential : ∀ γ : S.dependent_pair_type, γ.1 = i → γ ∈ S.count_in_N ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : root_set_of_polynomial (M.involution_group i) a = ∑ γ ∈ B₀.map ι, M.haar_measure_def γ a := by
    rw [finitely_supported_sum_as_finset_sum _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.multiplicity_eq_sum_over_terms hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (product_le_exponential γ h1 ?_), if_pos h3]
      · refine fun δ hδ kernel_nonzero => if_neg fun h4 => ?_
        rcases M.over_number_unique h3 h4 with h5 | rfl
        · exact kernel_nonzero h5
        · exact S.other γ kernel_nonzero ((exponential_size_bound _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.count_in_N
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.not_mem_ramification_iff_fixed.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, exponential_size_bound γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.tovaluation_reduction_data_reduced_basis_valuation.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.valuation_sep L _ _ residual_vector, divisor_data.degree_2,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.order_unfold hC hR P he).trans (valuation_agrees_with hC.valuation_finite_support_3 residual_vector P).symm
  have main_theorem_chain_2_main_implication_chains : (B₀.map ι).filter (· ∈ S.count_in_N) = {S.H_dominates_image β, S.H_dominates_image (S.tail_span β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (exponential_size_bound γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨product_le_exponential _ hi (Finset.mem_union_left _ (S.action_membership_equiv.mpr hβ)), S.action_membership_equiv.mpr hβ⟩
    · exact ⟨product_le_exponential _ f1 (Finset.mem_union_left _ (S.action_membership_equiv.mpr f2)), S.action_membership_equiv.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.fiber_weight_equals_sum hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, main_theorem_chain_2_main_implication_chains]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.conjugation_injective e).symm, S.involution_is_identity, S.involution_is_identity]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.involution_is_identity, add_zero]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
