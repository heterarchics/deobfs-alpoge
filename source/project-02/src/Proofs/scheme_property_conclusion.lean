import Proofs.valuation_ring_derivations
import Proofs.valuation_subring_scheme
import Proofs.valuation_ring_approximation

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

theorem done (k : Scheme.scheme_data_bundle) (c : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation) (s : full_equivalence_data.formally_smooth_derivation_equiv) : global_height_conjecture :=
  torsor_construction k c s (index_type_constructor k c (implies_valuation_ring_core_2 (fun _ => chain_property) k c) (implies_valuation_ring_core_3 (fun _ => chain_property) k c))

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
