import Mathlib
import Proofs.polynomial_vanishing_bounds
import Proofs.witt_vector_matrix_action
import Auxiliary.geometric_series_orthogonality
import Auxiliary.geometric_series_inequalities
import Auxiliary.witt_vector_teichmuller
import Proofs.height_data_distance
import Proofs.abc_height_conjecture

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def auxiliary_degree_bound_diophantine_complexity_bounds (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def coprime_log_inequality_property (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c))

end bounded_height_framework.adelic_transcendence_setup
