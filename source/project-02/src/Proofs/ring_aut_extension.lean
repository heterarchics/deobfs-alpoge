import Proofs.affine_spec_factorization
import Proofs.computable_function_closure
import Proofs.companion_matrix_encoding

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

structure ring_aut_extension_structure {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (short_element_data f)) (φ : short_element_data f →+* dual_algebraic_closure_Q) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut dual_algebraic_closure_Q, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (preserved_under_relation r x)
  extend : ∀ r ∈ Z, preserved_under_relation r (punctured_nhdb_image_power f) = r ∧ ∃ γ : RingAut dual_algebraic_closure_Q, ∀ x, γ (φ x) = φ (preserved_under_relation r x)

def measure_small_structure (H : ℕ) (z : dual_algebraic_closure_Q) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end matrix_quadratic_forms.solution_search_encoding
