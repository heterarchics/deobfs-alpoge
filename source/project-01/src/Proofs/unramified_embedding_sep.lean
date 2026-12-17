import Proofs.prime_kernel_square
import Proofs.witt_vector_frobenius_5

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem unramified_embedding_separation_algebraic_number_theory_minkowski_3 : unramified_embedding_separation_algebraic_number_theory_minkowski_2 := fun _ _ _ P =>
  ⟨fun τ => prime_not_in_kernel_square P τ, fun τ τ' h => ring_hom_unique_by_zeroth_coefficient P τ τ' h⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
