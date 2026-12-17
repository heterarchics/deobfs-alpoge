import Proofs.padic_norm_cover_existence
import Proofs.companion_matrix_algebra

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec rational_grid_height_bounds

structure galois_descent_structure {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (short_element_data f)) (φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (alt_preserves_relation r x)
  extend : ∀ r ∈ Z, alt_preserves_relation r (exists_root_extending_independent_tuple f) = r ∧ ∃ γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ x, γ (φ x) = φ (alt_preserves_relation r x)

def is_algebraic_bounded_solution_search_encoding (H : ℕ) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end matrix_quadratic_forms_2.solution_search_encoding
