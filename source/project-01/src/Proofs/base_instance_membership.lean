import Proofs.witt_vector_filtration_3

namespace bounded_height_framework_2.witt_vector_valuation_filtration

theorem base_instance : ideal_membership_prop := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have h_c_exists_2 : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left h_c_exists_2 : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end bounded_height_framework_2.witt_vector_valuation_filtration
