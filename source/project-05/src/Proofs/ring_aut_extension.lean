import Proofs.affine_spec_factorization
import Proofs.computable_function_closure
import Proofs.companion_matrix_encoding

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

structure ring_aut_extension_structure {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (short_element_data f)) (φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut algebraic_closure_Q_galois_scheme_definitions, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (preserved_under_relation r x)
  extend : ∀ r ∈ Z, preserved_under_relation r (tensor_decomposition_full f) = r ∧ ∃ γ : RingAut algebraic_closure_Q_galois_scheme_definitions, ∀ x, γ (φ x) = φ (preserved_under_relation r x)

def bounded_height_solution_search_encoding (H : ℕ) (z : algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end matrix_quadratic_forms.solution_search_encoding
