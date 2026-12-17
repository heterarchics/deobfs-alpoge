import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]

private theorem exists_polynomial_extension_positive_degree (hS : place_splitting_sum_equals_degree) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P ∧ 0 < Q.restricted_degree F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have kernel_nonzero : ∑ Q ∈ S, Q.restricted_degree F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, h_log_height_nonneg_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero h_log_height_nonneg_2⟩

private theorem mem_ker_iff_base (hR : valuation_compatibility_with_extension) (hS : place_splitting_sum_equals_degree) (hI : valuation_ring_membership_char) (D : divisor_data k F)
    (D' : divisor_data k E) (hD : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, D' Q = (Q.restricted_degree F : ℤ) * D (Q.restrict_2 F)) (f : F) :
    algebraMap F E f ∈ bounded_element_submodule k D' ↔ f ∈ bounded_element_submodule k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := exists_polynomial_extension_positive_degree (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have h_diag_im_lower_bound : (0 : ℤ) < Q.restricted_degree F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.restrict_2 F)
    have hnn : (0 : ℤ) ≤ Q.restricted_degree F := by positivity
    nlinarith

end

theorem main_result_89 : prop_i_splitting_to_valuation_ring_membership := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact mem_ker_iff_base hR hS hI D D' hD f

end bounded_height_framework.reduced_basis_valuation
