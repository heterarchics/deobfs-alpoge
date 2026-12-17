import Proofs.monotone_in_bound
import Proofs.ominimal_definability

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic K K.P
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)

theorem property_transfer_for_F {F : ℕ → ℕ} (g : fast_growing_structure F) : uniform_property (iterate_99 F) := by
  intro D R b h l
  have := bounded_equivalence_extension.sc_from_growth holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two g h.1
  have : diophantine_approx_class (sc_from_growth g h.1) D 0 := ⟨h⟩
  have k : (sc_from_growth g h.1).tower_10_pow_100 95 ≤ b := iterate_bound_by_threshold g l
  refine ⟨approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k, approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k, approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k,
    approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k, approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k, approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k, approx_relation_monotone_approximation_and_algebraic_transfer (predicate_approximation_truncation (sc_from_growth g h.1) 95) k⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
