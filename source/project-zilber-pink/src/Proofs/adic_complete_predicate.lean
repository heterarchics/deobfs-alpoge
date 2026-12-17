import Proofs.galois_cocycle_matrices
import Proofs.bounded_field_degree_2
import Proofs.adic_completeness
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
variable {n l p N M : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : sq_matrix n A} {Z : vec_2 n A} {φ : A →+* A}
theorem generic_predicate_from_adic_complete {Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop}
    (h : ∀ p n l (H : graded_structure n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A) → Q p H μ Λ c) : prime_bounded_dot_product_condition (term_lkhxgh := (Nat.mul 30 (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2))) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) Q :=
  fun n l H s => (adic_completeness_from_prime_bound s).compose_bounded_search_witness fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
