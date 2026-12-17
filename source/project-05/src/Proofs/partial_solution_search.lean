import Proofs.compatible_morphism_props
import Proofs.system_data_valid_solution
import Proofs.diophantine_lattice_search

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open Finset Matrix factorial_growth_bounds_and_computability

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def partial_search_for_solutions (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (solution_encoding_type n)) :=
  (Nat.rfind fun B => Part.some (decide (bounded_search_with_property T H B fun _ => True))).map (finite_search_yields_rational_solution T δ b k H)

def full_partial_solution_search (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (solution_encoding_type n)) :=
  let S := aux_bne_expression (b + n) (diophantine_bound T δ b) E
  let k := (aux_func_bS_composition (b + n) S).factorial
  partial_search_for_solutions T δ b k (aux_func_bnS_expansion (b + n) (diophantine_bound T δ b) S + 2 * scaled_tower_exponent_bound b k ^ 2)

def full_partial_solution_search_definition (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (solution_encoding_type n)) :=
  full_partial_solution_search T (composed_bound_function_matrix_quadratic_forms e C (b + n)) δ b

noncomputable def encode_2 {K : intermediate_field_Q_galois_scheme_definitions} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : algebraic_closure_Q_galois_scheme_definitions :=
  (∑ i, v i • β i : K)

noncomputable def solution_encoding_type.mv_to_adjoin {K : intermediate_field_Q_galois_scheme_definitions} (β : Module.Basis (Fin n) ℚ K) (x : solution_encoding_type n) :
    system_data_type :=
  (x.1.map (encode_2 β), x.2.map (·.map (Prod.map (encode_2 β) id)))

end matrix_quadratic_forms.solution_search_encoding
