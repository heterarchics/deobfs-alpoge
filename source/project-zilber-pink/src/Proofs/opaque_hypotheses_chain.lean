import Proofs.spectral_valuation_conditions
import Proofs.special_submodule_idempotent
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.homogeneous_poly_membership
open Matrix

theorem opaque_theorem_with_five_hypotheses (bs : divisibility_base_property) (partial_sum_mul_element : bounded_lattice_approximation) (al : master_axioms) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (field_descent_valuation_3 : F.field_descent_valuation) : ad_image_span_condition := fun D M M0 block_matrix_type t x => by
  obtain ⟨U, u, s, sp⟩ := galois_descent_framework.special_submodule_idempotent.extract_witness_from_existential_bounded_field_degree_framework bs partial_sum_mul_element al derive_transcendence_axioms_from_chain field_descent_valuation_3 D M M0 block_matrix_type
  have top := ((field_descent_valuation_3 D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.tag_of M), ?_⟩)
  simp [int_vec_to_rat]

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.homogeneous_poly_membership
