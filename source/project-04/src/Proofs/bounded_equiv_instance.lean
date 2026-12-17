import Proofs.root_set_equivalence
import Proofs.poly_eval_pair_decomp

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.arithmetical_definability
theorem K_satisfies_bounded_equivalence_instance : K.bounded_equivalence_instance_one := main_result_effective_bounds_proofs (T := base_scale_factor) (fun _ => eq_relation_is_equivalence) fun _ _ => eq_relation_core_property
end fast_growing_bounds_algebraic.arithmetical_definability
