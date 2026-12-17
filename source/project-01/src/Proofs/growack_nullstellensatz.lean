import Proofs.span_submodule_heights
import Proofs.poly_eval_hom_spans
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.row (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (growack_properties_imply_nullstellensatz_bound : theta_abelian_variety_heights.nullstellensatz_degree_bound_theta_abelian_variety_heights) : theta_abelian_variety_heights.property_via_theta_abelian_variety_heights := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => theta_abelian_variety_heights.P.decomposable_predicate.index_type_constructor growack_function_properties_holds growack_properties_imply_nullstellensatz_bound (m.ext L h) m.cut m.le.1 ν a b hb
