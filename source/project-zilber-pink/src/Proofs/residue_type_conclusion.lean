import Proofs.idempotent_continuation
import Proofs.bounded_nilpotency_index
import Proofs.auxiliary_growth_bound
import Proofs.level_structure_finite_index
import Proofs.ball_inclusion_dichotomy
import Proofs.analytic_continuation_aux
import Proofs.transcendence_size_bound
import Proofs.height_bound_generators
import Proofs.height_integrality_bound

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem residue_type_conclusion (e : finite_ideal_generator_completeness_good_triples_height) (t : existence_of_polynomial_representation) (s : lie_subalgebra_decomposition_existence) (n : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.group_representation_closure_property) : composite_structure :=
  ⟨K.lift_map_ring_equiv_compat, e, finsupp_of_tuple, auxiliary_result_J finsupp_of_tuple, hb e, max_distance n e, main_nilpotency_result, s, pair_height_add t, arithmetic_condition_from_level_orbit_closure_and_subspace_codimension, global_result_from_h0, size⟩

end good_triples_height.J
