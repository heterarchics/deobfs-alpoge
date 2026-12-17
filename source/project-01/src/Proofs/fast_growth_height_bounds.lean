import Proofs.integral_closure_equiv
import Proofs.explicit_height_formula
import Proofs.langlands_t_sequence_bounds

namespace matrix_quadratic_forms_2.ring_like_structure_on_relation

def good_basis_data (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def iterated_99_composition (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def shifted_bound_function_algebraic_independence_bounding (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open factorial_growth_bounds_and_computability in
def height_bound_conjunction : Prop := ∀ G, good_basis_data G →
  (∀ g d k, combined_growth_bound_matrix_quadratic_forms G (shifted_bound_function_algebraic_independence_bounding G) (g, d, k) ≤ iterated_99_composition^[2] G (g + d + k)) ∧
  (∀ g d, iterated_pair_second_component G (shifted_bound_function_algebraic_independence_bounding G) g d ≤ iterated_99_composition^[2] G (g + d)) ∧
  (∀ b n, let S := bounding_function_b_n_E b n (composed_bound_function_matrix_quadratic_forms G (shifted_bound_function_algebraic_independence_bounding G) b)
    (aux_func_bS_composition b S).factorial + aux_func_bnS_top_level b n S + aux_func_bnS_expansion b n S +
      abelian_variety_classification.complexity_bound_composition G (shifted_bound_function_algebraic_independence_bounding G) b n ≤ iterated_99_composition^[2] G (b + n)) ∧
  (∀ g k N n, explicit_height_bound_formula_matrix_quadratic_forms G (shifted_bound_function_algebraic_independence_bounding G) g k N n ≤ iterated_99_composition^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, final_bound_matrix_quadratic_forms e C g N d ≤ iterated_99_composition^[2] G (g + N + d)

end matrix_quadratic_forms_2.ring_like_structure_on_relation
