import Proofs.computable_function_closure
import Proofs.standard_etale_chart
import Proofs.finite_set_fixes_point

namespace lattice_reindexing_linear_maps.is_fourier_type

open galois_stabilizer_arithmetic kz_exponential_property Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits approximation_spec_factorization etale_algebra_analytic_topology TensorProduct standard_etale_charts
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem finite_stabilizer_of_polynomial (P : kz_exponential_property.main_structure_unitary_approximation_setup A) : ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact finite_set_fixes_point_proof P

end lattice_reindexing_linear_maps.is_fourier_type
