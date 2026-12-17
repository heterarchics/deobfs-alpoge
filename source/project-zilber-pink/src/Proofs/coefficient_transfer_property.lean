import Proofs.self_referential_existence
import Proofs.vanishing_bound_witnesses
import Proofs.integral_adjoin_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.X
open almost_complex_lattice_automorphic
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def lift_property_through_extension := bounded_existence_for_predicate F galois_descent_iterated_bounds.implication_via_W_direct
def exists_bounded_solution_with_divisibility : Prop := ∀ D n R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → D.n ≤ n → n ≤ R → galois_descent_iterated_bounds.exists_bounded_solution_with_divisibility S D n (F R)
def property_b_construction := inductive_statement F (galois_descent_iterated_bounds.exists_decomposition_with_denominator_bound S)
def transfer_property_coefficient_bounds : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition (F R) D
def secondary_theorem_hypotheses : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → 2 < r₀ → r₀ ≤ R → bounded_field_degree_framework.main_conjunction_structure S D (F R) r₀
end fast_growing_bounds_algebraic.X
