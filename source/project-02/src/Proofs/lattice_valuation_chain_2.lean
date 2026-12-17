import Proofs.reduced_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField

theorem prop_j_l_m_alias : prop_j_l_m := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨h_hom_bound, π, -, -, add_order_eq_n⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have applied_result : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.stdBasis_x N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.stdBasis_x N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, neg_log (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, add_order_eq_n b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t applied_result] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem applied_result (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).to_fin_conversion ⟨a, ha⟩, add_order_eq_n b ⟨a, ha⟩⟩⟩
  have := h_hom_bound
  obtain ⟨z, hz⟩ := c.h_val_surjective L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [add_order_eq_n b z, hz]
  simp

end bounded_height_framework.reduced_basis_valuation
