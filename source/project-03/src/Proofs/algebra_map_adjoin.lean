module
public import Proofs.simultaneous_vanishing_lift_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}
def algebra_map_option_sum (g M : ℕ) : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) → fraction_ring_of_integral_domain g :=
  fun o => algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
    (o.elim (algebraMap ℂ (mv_polynomial_over_mv g) (root_of_unity_exponential M)) (Sum.elim (scaled_matrix_function M) (Sum.elim (frame_polynomial_gaussian_theta_transformations M) (frame_determinant_element M))))

def option_sum_to_nat_simultaneous_vanishing_lift (g M : ℕ) : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => dimension_formula_g g) fun _ => g + 2))

abbrev adjoin_subalgebra_from_range (g M : ℕ) : Subalgebra ℚ (fraction_ring_of_integral_domain g) := Algebra.adjoin ℚ (Set.range (algebra_map_option_sum g M))

abbrev subfield_closure_from_range (g M : ℕ) : Subfield (fraction_ring_of_integral_domain g) := Subfield.closure (Set.range (algebra_map_option_sum g M))

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
