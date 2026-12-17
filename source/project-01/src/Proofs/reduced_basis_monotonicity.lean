import Proofs.witt_vector_filtration_22

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration

theorem reduced_basis_monotonicity_holds : reduced_basis_monotonicity_statement := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨det_bound_divisibility, exists_orthogonal_nilpotent_element⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero det_bound_divisibility
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (exists_orthogonal_nilpotent_element k).2 _ (exists_orthogonal_nilpotent_element k').1 (hind.notMem_span_image hout)

end bounded_height_framework_2.witt_vector_valuation_filtration
