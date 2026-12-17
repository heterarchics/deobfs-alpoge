import Proofs.multivar_poly_aeval_lift
import Proofs.homogeneous_degree_poly
import Proofs.polynomial_partial_derivations
import Proofs.truncation_degree_bounds
import Proofs.resultant_map_commutes
import Proofs.power_basis_resultant
import Proofs.univariate_bivariate_eval_2
import Proofs.irreducible_lift_derivative
import Proofs.homogeneous_scaling_bound

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds.coordinate_ring_property
open D Polynomial

variable {F : Type} [Field F]

theorem hilbert_irreducibility_degree_bound_root_height_and_homogeneous_degree [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : smooth_homogeneous N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : analytic_growth_bounds F, h ∣ residue_map_abbrev (normalized_aeval G u v) (derivative (normalized_aeval G u v)) →
      h ∣ residue_map_abbrev (normalized_aeval G u v) (weighted_derivative_combination (normalized_aeval G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := normalized_aeval G u v
  have hF : quotient_etale_pderiv_vanishing 1 N G' := homogeneous_poly_degree_divisibility hS.1 hc
  have hΔ : residue_map_abbrev G' (derivative G') ≠ 0 := monic_irreducible_lift_derivative_nonzero hF.monic (irreducible_after_lift_coordinate_change hS hc)
  obtain ⟨j, hj, eval2_eq_upper_half⟩ := nonvanishing_j_bound hF hΔ (fun x y z hp => nonvanishing_lifted_derivatives hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have total_coeff_degree : (residue_map_abbrev G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) := derivative_is_homogeneous hF
  have h0 : h.totalDegree = 0 := by
    refine common_factor_of_homogeneous_is_constant total_coeff_degree hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [resultant_map_commutes_root_height_and_homogeneous_degree _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (resultant_eval_zero_iff_common_root (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _ x z).1 hΦ
    exact eval2_eq_upper_half x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end bounded_height_framework.diophantine_height_bounds.coordinate_ring_property
