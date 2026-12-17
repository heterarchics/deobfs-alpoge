import Proofs.bounded_height_existence
import Proofs.tangent_space_surjectivity

namespace matrix_quadratic_forms

open galois_stabilizer_spec

theorem existence_of_structured_decomposition_matrix_quadratic_forms {K : intermediate_field_Q_galois_stabilizer_arithmetic} (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ tree_truncation_data X σ), schematization_data (U := U) t u := by
  obtain ⟨c⟩ := kz_exponential_property.kz_exponential_property_holds K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end matrix_quadratic_forms
