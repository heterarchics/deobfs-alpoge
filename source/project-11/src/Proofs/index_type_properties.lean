import Proofs.opaque_computability_aux
import Proofs.ramified_bound_props
import Proofs.polynomial_height_bounds

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds

theorem computable_index_type : Computable₂ bound_function_d_g :=
  ((opaque_function_is_primitive_recursive 5).comp (Primrec.nat_mul.comp
    (bounded_model_framework.primrec_two_pow_density_counting_properties.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (bounded_model_framework.primrec_two_pow_density_counting_properties.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (bounded_model_framework.primrec_two_pow_density_counting_properties.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem index_type_inhabited (normalized_weyl_element : witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2) :
    minimal_poly_height_bounds.good_function_properties auxiliary_nat_function_definition :=
  auxiliary_function_satisfies_opaque_predicate height_bound_main.bounded_poly_closure_main_result normalized_weyl_element

theorem index_type_nontrivial (normalized_weyl_element : witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2) : bound_properties_conjunction :=
  bound_properties_from_s (extract_state height_bound_main.bounded_poly_closure_main_result) seq_elem normalized_weyl_element

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
