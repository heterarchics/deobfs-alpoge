import Proofs.reduced_arithmetic_data
import Proofs.frame_extension_prop
import Proofs.lattice_reduction_approximation
import Proofs.rank_cover_bound
import Proofs.dual_basis_approximation_chain

namespace bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds

theorem done (h : lattice_reduction_axioms_reduced_basis_valuation) : frame_extension_property ∧ frame_basis_decomposition_statement ∧ coordinate_jacobian_bound ∧ combined_axioms_bundle ∧ differential_operator_structure :=
  have c := h.def_X
  have a := h.combined_axioms c
  have G : setup_hypotheses_bundle := ⟨c, a, h.valuation_approximation_4 c a⟩
  have K := h.loc G
  have W := (h.triple_from_pair G K).1
  have m := (h.multi_block_zeta G K W).1
  have r := h.full_implies_reduced
  ⟨ad_implies a, implies_reduced_basis_valuation (ad_implies a) r.upper_range_set_is_closed r.connected,
    quadratic_recurrence_from_full_axiom_set c a m W.triple_from_pair W.finite_rank_formula_2 r.flatten_triple_indexed_function r.upper_range_set_is_closed r.delta_lacunary_formula (main_theorem_as_implication_chain c m W.triple_from_pair W.finite_rank_formula_2 r.connected)
      (main_implication_chain_dual_basis_and_approximation G K (h.nodal G K W m).2), a, W.triple_from_pair⟩

end bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds
