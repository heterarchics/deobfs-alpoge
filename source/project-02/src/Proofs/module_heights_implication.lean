import Proofs.valuation_chart_existence
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem main_result_254 : skeleton_axioms_to_image_validity_implication := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R hS hq
  have nd : ∀ β, β ∈ E ∨ S.H_dominates_image β ∈ E → β ∈ S.count_in_N := fun β hβ =>
    hβ.elim (fun h => (hE _ h).1) fun h => S.action_membership_equiv.mp (hE _ h).1
  have d0 : ∀ β, β ∈ E ∨ S.H_dominates_image β ∈ E → S.d β.1 = 0 := fun β hβ => ((hq β (nd β hβ)).mp hβ).1
  have v2 : ∀ β, β ∈ E ∨ S.H_dominates_image β ∈ E → S'.val (e.ι β.1) = 2 := fun β hβ => by
    have h1 := (h L S).1 β.1
    rw [d0 β hβ, (hS _).2 (d0 β hβ)] at h1
    rw [R.val]
    omega
  have nb : ∀ β, (∃ ε ∈ E, (β = ε ∨ β = S.H_dominates_image ε) ∧ (S'.H_dominates_image (e.up β)).1 = new ε) ∨
      (¬(β ∈ E ∨ S.H_dominates_image β ∈ E) ∧ (S'.H_dominates_image (e.up β)).1 = e.ι (S.H_dominates_image β).1) := by
    intro β
    by_cases h1 : β ∈ E
    · exact .inl ⟨β, h1, .inl rfl, (R.cut β h1).1⟩
    by_cases h2 : S.H_dominates_image β ∈ E
    · exact .inl ⟨_, h2, .inr (S.involution_is_identity β).symm, by simpa [S.involution_is_identity] using (R.cut _ h2).2⟩
    · exact .inr ⟨not_or.mpr ⟨h1, h2⟩, by rw [R.keep β h1 h2, e.fst]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨β, rfl, hβ⟩, rfl⟩
    exact ⟨(e.genus_2 _).trans ((hS _).2 (d0 β hβ)), .inr (v2 β hβ)⟩
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ ⟨_, ⟨δ, rfl, hδ⟩, h2⟩
    obtain ⟨β, rfl⟩ := e.surjective_cover β' _ h1.symm
    rcases nb β with ⟨ε, hε, -, h3⟩ | ⟨h3, h4⟩
    · exact (R.exists_independent_single_family ε hε).1 _ (h2.trans h3)
    · refine h3 ((hq β ((R.nodes β).mp hn)).mpr ⟨?_, ?_⟩)
      · rw [← e.ι.injective (h1.trans (e.fst β))]
        exact d0 γ hγ
      · rw [← e.ι.injective (h2.trans h4)]
        exact d0 δ hδ
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ - hf
    obtain ⟨f1, f2, -, parametric_hypotheses_imply_cardinality_bound⟩ := (h L S').2.2.2.1 β' hn (h1 ▸ v2 γ hγ)
    have h2 := (parametric_hypotheses_imply_cardinality_bound _ (S'.action_membership_equiv.mpr f1)).mpr (.inr rfl)
    obtain ⟨γ₁, g1⟩ := e.surjective_cover _ _ h1.symm
    obtain ⟨γ₂, g2⟩ := e.surjective_cover _ _ (h2.trans h1.symm)
    have ne : γ₂ ≠ γ₁ := fun h => f2 (S'.conjugation_injective (by rw [← g1, ← g2, h]))
    have T_r_determine_point : γ₂.1 = γ₁.1 := e.ι.injective (by rw [← e.fst, ← e.fst, g1, g2, h2])
    have h3 := (parametric_hypotheses_imply_cardinality_bound (e.up γ) ((R.nodes γ).mpr (nd γ hγ))).mp ((e.fst γ).trans h1)
    rw [← g1, ← g2] at h3
    have h4 : (S'.H_dominates_image (e.up γ₂)).1 = (S'.H_dominates_image (e.up γ₁)).1 := by rw [g1, g2, S'.involution_is_identity, S'.involution_is_identity, hf]
    rcases nb γ₁ with ⟨ε, hε, a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nb γ₂ with ⟨ε', hε', exponential_size_bound, product_le_exponential⟩ | ⟨exponential_size_bound, product_le_exponential⟩
    · obtain rfl : ε' = ε := R.inj hε' hε (by rw [← a2, ← product_le_exponential, h4])
      have main_composite_vanishing_transfer := S.other ε' (S.mem_onepoint_image_iff.mp (hE _ hε).1)
      rcases a1 with rfl | rfl <;> rcases exponential_size_bound with rfl | rfl
      exacts [ne rfl, main_composite_vanishing_transfer T_r_determine_point, main_composite_vanishing_transfer T_r_determine_point.symm, ne rfl]
    · exact (R.exists_independent_single_family ε hε).1 _ (by rw [← a2, ← product_le_exponential, h4])
    · exact (R.exists_independent_single_family ε' hε').1 _ (by rw [← a2, ← product_le_exponential, h4])
    · rcases h3 with h3 | h3
      exacts [a1 (e.up.injective h3 ▸ hγ), exponential_size_bound (e.up.injective h3 ▸ hγ)]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
