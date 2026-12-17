import Proofs.valuation_chart_existence
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem prop_implication_chain_3_main : skeleton_axioms_extension_constraints_implication := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R
  refine ⟨fun i => by rw [(h L S').1, (h L S).1, e.genus_2, R.val], ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · have h1 : (Finset.univ : Finset S'.ι) = Finset.univ.map e.ι ∪ E.image new := by
      ext i'
      simpa using R.all i'
    have h2 : Disjoint (Finset.univ.map e.ι) (E.image new) := by
      rw [Finset.disjoint_left]
      intro i' h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨β, hβ, h3⟩ := Finset.mem_image.mp h2
      exact (R.exists_independent_single_family β hβ).1 i h3.symm
    change Finset.univ.card = Finset.univ.card + _
    rw [h1, Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_image_of_injOn R.inj]
  · rw [(h L S').1, (R.exists_independent_single_family β hβ).2.1, (R.exists_independent_single_family β hβ).2.2]
    rfl
  · have n1 := (hE β hβ).1
    have ne : S'.H_dominates_image (e.up β) ≠ S'.H_dominates_image (e.up (S.H_dominates_image β)) := fun h =>
      S.mem_onepoint_image_iff.mp n1 (e.up.injective (S'.conjugation_injective h)).symm
    have h1 : ({S'.H_dominates_image (e.up β), S'.H_dominates_image (e.up (S.H_dominates_image β))} : Finset S'.dependent_pair_type) = S'.count_in_N.filter fun γ => γ.1 = new β := by
      refine Finset.eq_of_subset_of_card_le (fun γ hγ => ?_) ?_
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Finset.mem_filter.mpr ⟨S'.action_membership_equiv.mpr ((R.nodes β).mpr n1), (R.cut β hβ).1⟩
        · rw [Finset.mem_singleton.mp hγ]
          exact Finset.mem_filter.mpr
            ⟨S'.action_membership_equiv.mpr ((R.nodes _).mpr (S.action_membership_equiv.mpr n1)), (R.cut β hβ).2⟩
      · rw [Finset.card_pair ne]
        exact (R.exists_independent_single_family β hβ).2.2.le
    intro γ hγ
    have := Finset.ext_iff.mp h1 γ
    simpa [hγ] using this.symm

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
