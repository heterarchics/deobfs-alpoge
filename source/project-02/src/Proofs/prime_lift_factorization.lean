import Proofs.prime_kernel_squared_split
import Proofs.charpoly_root_mod_ideal
import Proofs.hensel_root_lift
import Proofs.charpoly_minpoly_degree
import Proofs.witt_vector_ring_hom
import Proofs.ring_hom_generator_equality

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem main_result_194 : prime_lift_factorization_through_square := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, left_kernel_of_one_minus_eps, h_decomp_9, hθ, h_gen_4, hgen⟩ := prime_not_in_ker_squared_decomposition P ψ hP
  obtain ⟨hr, hd⟩ := charpoly_root_and_derivative_nonzero_mod_p P ψ J θ left_kernel_of_one_minus_eps h_decomp_9 hθ h_gen_4 hgen
  obtain ⟨β, hβ, beta_ne_zero⟩ := hensel_lift_simple_root P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := root_gives_ring_homomorphism P θ (minpoly_degree_equals_finite_rank_algebraic_number_theory_minkowski P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, ring_hom_equality_from_generator P _ ψ J θ left_kernel_of_one_minus_eps hθ h_gen_4 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, beta_ne_zero]

end bounded_height_framework.algebraic_number_theory_minkowski
