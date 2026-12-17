import Proofs.transcendental_element_existence
import Proofs.algebraic_closure_cardinality
namespace bounded_height_framework.algebraic_independence_bounding
open transcendental_element_existence

theorem first_implication_result : master_bundle_implies_model_theory_axioms := fun iterate_satisfies_property =>
  { embed := exists_algebraic_independent_complex_extension
    shadow := sequence_property_preserved_under_equivalence
    witness := existence_algebraic_solution
    free := equivalence_preserved_under_composition
    relation := algebraic_iff_polynomial_vanishes iterate_satisfies_property.code
    avoid := existence_of_transcendental_element_transcendental_element_existence }

end bounded_height_framework.algebraic_independence_bounding
