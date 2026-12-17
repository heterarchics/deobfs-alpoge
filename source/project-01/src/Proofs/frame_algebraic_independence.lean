module
public import Proofs.algebra_map_adjoin
import Proofs.derivation_alg_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}
theorem nonzero_frame_implies_algebraic_independence {f : Frame g M} (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => embed_into_ring_of_integers (g := g) M (f i) := by
  classical
  have det_ratio_eq : bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => theta_series_with_characteristic (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [frame_polynomial_gaussian_theta_transformations, residue_integral_transform, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (invertible_matrix_opens g : Set (extended_domain_as_option g → ℂ)) :=
    fun x hx y hy a b ha hb hab => positive_definite_set_is_convex hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => theta_series_with_characteristic (g := g) M (f s) :=
    (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.algebraic_independence_on_preconnected hconv.isPreconnected det_ratio_eq).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))
    (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
