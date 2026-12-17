import Proofs.dual_extension_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open NumberField Height elimination_height_bounds

namespace sum_subtype_equivalences

def subtype_sum_inl_equiv (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = true} ≃ κ where
  toFun l := l.1.getLeft l.2
  invFun k := ⟨.inl k, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv k := rfl

def subtype_sum_inr_equiv (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = false} ≃ τ where
  toFun l := l.1.getRight (by simpa using l.2)
  invFun t := ⟨.inr t, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv t := rfl

end sum_subtype_equivalences

open sum_subtype_equivalences in
theorem sum_subtype_equiv_pair : sum_subtype_equivalences := by
  intro κ τ F _ _ _ _ c z Λ
  refine ⟨?_, ?_, ?_⟩
  · rw [log_height_by_label, ← logHeight_comp_equiv (subtype_sum_inl_equiv κ τ) c]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => rfl
    | inr t => simp at h
  · rw [log_height_by_label, ← logHeight_comp_equiv (subtype_sum_inr_equiv κ τ) z]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => simp at h
    | inr t => rfl
  · unfold bounded_height_framework.decomposition_data_divisor_weight_renamings.defect_sum_over_finite_places
    refine finsum_congr fun w => ?_
    congr 1
    apply propext
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, l', hl', hw⟩
      cases l' with
      | inl k => simp at hl'
      | inr t' => exact ⟨t, ht, t', rfl, hw⟩
    · rintro ⟨t, ht, t', -, hw⟩
      exact ⟨.inr t, ⟨t, ht, rfl⟩, .inr t', rfl, hw⟩
