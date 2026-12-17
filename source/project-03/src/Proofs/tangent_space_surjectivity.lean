import Proofs.analytic_section_evaluation
import Proofs.exponential_object_data

namespace kz_exponential_property

open galois_stabilizer_arithmetic Filter Topology CategoryTheory AlgebraicGeometry Limits approximation_spec_factorization etale_algebra_analytic_topology Matrix TensorProduct standard_etale_charts
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem kz_exponential_property_holds : kz_exponential_property_2 := fun _ X => by
  obtain ⟨C⟩ := exists_chart_at_dim X
  exact ⟨⟨C.U, C.s, fun σ => (C.analytic_factorization_through_s σ).imp fun _ h => h.1⟩⟩

theorem tangent_space_surjectivity_main_result : tangent_space_surjectivity_condition := fun _ _ _ _ _ _ h => (standard_etale_charts.brumer_rattaj_main_estimate h).1

end kz_exponential_property
