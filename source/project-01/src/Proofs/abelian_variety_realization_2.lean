import Proofs.theta_abelian_heights
import Proofs.abelian_variety_number_field
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.sc_iterate_predicate : theta_abelian_variety_heights.abelian_variety_realization := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := lattice_reindexing_linear_maps.finite_cover_structure.existence_of_number_field_model t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩
