import Proofs.bounded_height_existence_2
import Proofs.tangent_space_surjectivity

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem existence_of_structured_decomposition_matrix_quadratic_forms {K : field_structure_def} (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ valuation_ring_structure X σ), schematization_data (U := U) t u := by
  obtain ⟨c⟩ := axiom_bundle.kz_exponential_property_holds K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end matrix_quadratic_forms_2
