import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem exists_good_tuple (hP : injective_mapping_existence) (hG : not_algebraically_independent_wrt_bound) (ht : transcendental_extension_setup L t) (hs : ratio_set_condition Φ s) (Y : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) :
    ∃ σ, good_function_structure_probabilistic_independence_bounds L t Φ s σ ∧ ∀ y ∈ Y, valuation_sum_construction Ω s σ y = 0 := by
  have := ht.valuation_field_infinite
  obtain ⟨Z, h0, morphism_evaluation_at_points⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, morphism_evaluation_at_points l hl⟩

theorem Indep.le (k : main_prop_structure) (hA : bounded_valuation_multiplicativity) (hN : witt_vector_poly_eval) (hM : field_galois_approximation) (ht : transcendental_extension_setup L t) (hs : ratio_set_condition Φ s)
    (hs' : ratio_set_condition Φ s') {σ φ : F} (hσ : good_function_structure_probabilistic_independence_bounds L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ bounded_element_submodule Ω (neg_low_s Ω s'))
    (hd : ∀ x, valuation_sum_construction Ω s' φ x = 0 ∨ valuation_sum_construction Ω s σ x = 0) : color_count L t s s' φ ≤ color_count L t s' s σ := by
  choose c c1 c2 matrix_divisibility_implies_subspace_preservation using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (valuation_sum_construction Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [valuation_sum_construction]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (integral_of_sigma_evaluation k hN ht hs'.1 h0 hφ).1)).2
  · simpa [color_count, norm_of_vector, c2] using e
  · obtain ⟨i, u, hu, e⟩ := matrix_divisibility_implies_subspace_preservation b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem degree_transfer_chain_implication : inter_independence_condition := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, ratio_set_condition Φ s → ratio_set_condition Φ s' →
      ratio_set_condition Φ' s → ratio_set_condition Φ' s' → good_function_structure_probabilistic_independence_bounds L t Φ s σ → good_function_structure_probabilistic_independence_bounds L t Φ' s' σ' →
      (∀ y ∈ (valuation_sum_construction Ω s σ).support, valuation_sum_construction Ω s' σ' y = 0) → color_count L t s' s σ = color_count L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, valuation_sum_construction Ω s' σ' x = 0 ∨ valuation_sum_construction Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', good_function_structure_probabilistic_independence_bounds L t Φ' s σ' → color_count L t s' s σ = color_count L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := exists_good_tuple hP hG ht h2 ((valuation_sum_construction Ω s σ).support ∪ (valuation_sum_construction Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := exists_good_tuple hP hG ht h3 (valuation_sum_construction Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end bounded_height_framework.scheme_height_bounds.Inter
