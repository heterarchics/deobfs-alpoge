import Proofs.wit_vector_properties
import Proofs.bounded_lattice_shift
import Proofs.approximation_basis_identity
import Proofs.bounded_weight_finset_2

namespace multivariate_polynomial_homogeneous

theorem main_result_19 : number_field_height_closure.algebraic_hypotheses :=
  witt_vector_filtered_ring.wit_vector_main_result

theorem basis_existence_property_proved : basis_existence_property_core_diophantine_approximation :=
  multivariate_polynomial_homogeneous.approximation_implies_basis_trivial_identity multivariate_polynomial_homogeneous.lattice_approximation_property_proof

theorem existence_good_polynomial_q3 :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      number_field_height_closure.main_existence_statement_number_field_height_closure_2 p K :=
  substitution_coefficient_estimates.main_result_char_p_field_substitution_coefficient_estimates

end multivariate_polynomial_homogeneous
