import Proofs.primitive_recursive_computability_2
import Proofs.bounded_height_covering
import Proofs.minkowski_degree_bounds
import Proofs.tower_height_recursive_bound
import Proofs.algebraic_height_house_bound_3

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework.height_bound_monomial_system

def computability_of_composed_function : Prop :=
  primrec2_pow_primitive_recursive_computability_3 → primcodable_arithmetic_closure → ∀ (s : ℕ) (auxiliary_complex_matrix_G_result kf : ℕ → ℕ), Computable auxiliary_complex_matrix_G_result → Computable kf →
    Computable₂ fun d t => threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t))

def computability_of_nested_composition : Prop :=
  primrec2_pow_primitive_recursive_computability_3 → primcodable_arithmetic_closure → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => inverse_matrix_is_positive cF d t (J d t) (Q d t)

def computability_of_primitive_recursive_computability_2 : Prop := primrec2_pow_primitive_recursive_computability_3 → primcodable_arithmetic_closure → Computable combined_degree_bound_bounded_height_framework

def computability_of_primitive_recursive_computability_3 : Prop := primrec2_pow_primitive_recursive_computability_3 → primcodable_arithmetic_closure → Computable hilbert_nullstellensatz_core.tower_height

def computability_of_primitive_recursive_computability_4 : Prop := primrec2_pow_primitive_recursive_computability_3 → primcodable_arithmetic_closure → Computable₂ bounded_height_framework.F.extended_degree_bound

end bounded_height_framework.E.weak_weight_structure
