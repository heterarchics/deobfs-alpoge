import Proofs.trivial_prop_imp
import Proofs.self_referential_existence
import Proofs.field_axiom_consequences
import Proofs.transcendence_bound_assembly

namespace fast_growing_bounds_algebraic.J
theorem exists_witness_bounded_search_witness (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : field_axiom_consequences.axiom_bundle := ⟨h.exists_witness_bounded_search_witness.vector_x, h.exists_witness_bounded_search_witness.ch⟩
theorem implies_X (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : X.auxiliary_condition_e := fun _ b =>
  ⟨b, ⟨24, le_trans (by decide) b, h.ch⟩, 2, le_trans (by decide) b, fun k _ _ => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.local_ring_discriminant.P.base_vectors_list k⟩
end fast_growing_bounds_algebraic.J
