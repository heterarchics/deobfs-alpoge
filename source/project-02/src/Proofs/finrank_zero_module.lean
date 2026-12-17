import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem frame_zero_finrank_one (hN : valuation_ring_implies_base) (hI : valuation_ring_membership_char) (hC : valuation_trivial_on_base_reduced_basis_valuation) {k F : Type} [Field k] [Field F]
    [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] : Module.finrank k (bounded_element_submodule k (0 : divisor_data k F)) = 1 := by
  have h : bounded_element_submodule k (0 : divisor_data k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := algebraMap_zero_in_valuation hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem conj_prop_j_holds : conj_prop_j_implication_chain := by
  intro h_matrix_eq hN hI hL hC k F _ _ _ _ Φ
  have h0 := h_matrix_eq k F Φ 0
  have hK := h_matrix_eq k F Φ Φ.K
  rw [sub_zero, frame_zero_finrank_one hN hI hC] at h0
  rw [sub_self, frame_zero_finrank_one hN hI hC] at hK
  have hd : (0 : divisor_data k F).degree_2 = 0 := by unfold divisor_data.degree_2; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end bounded_height_framework.reduced_basis_valuation
