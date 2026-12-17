import Proofs.adic_ring_hom_lifting
import Proofs.bounded_field_degree_2
import Proofs.adic_completeness
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.adic_lifting_conditions
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition is_symplectic_form
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : presentation_data_pade_approximation_main p W m}
  {β : A →+* B}
def regular_element_congruence_condition : Prop := prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], p_adic_complete_regular p A → filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ lattice_relation_data p H μ σ N,
  strict_weight_vanishing H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem regular_element_condition_holds : regular_element_congruence_condition := fun _ _ H s => (adic_completeness_from_prime_bound s).compose_bounded_search_witness fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.scaled_matrix_entry_expansion),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.scaled_matrix_entry_expansion), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.uniform_ball i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from algebraic_group_decomposition.ad_single_basis_image i] at this
      rw [algebraic_group_decomposition.ad_single_basis_image]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (vector_x fun i j => not_imp_comm.1 ((γ.group_G_le_weight_submonoid h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, map_ring_homomorphism, diagonal_twist, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (is_unit_det_of_is_unit ((γ.G_is_in_domain h).1.map j.mapMatrix)).isRegular⟩
end almost_complex_lattice_automorphic.pade_approximation_main.adic_lifting_conditions
