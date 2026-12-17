import Proofs.hasse_deriv_transport
import Proofs.bounded_field_degree_2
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
variable {n l p m : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : matrix_inverse_data n m R} {x x' : R →+* A} {Y G G' : sq_matrix n A} {φ : A →+* A} {ψ : B →+* B}
theorem compose_quantifier_bounds {n_dim_2 term_jgvlvl : ℕ} {s_t_type s_t : fast_growing_bounds_algebraic.Y.bound_predicate} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (h : prime_bounded_dot_product_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : prime_bounded_dot_product_condition (term_lkhxgh := term_jgvlvl) (Sₜ := s_t) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : prime_bounded_dot_product_condition (term_lkhxgh := (Nat.mul 30 (Nat.add (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2) term_jgvlvl))) (Sₜ := (s_t_type).tower_le_prod (s_t)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
