import Proofs.homogeneous_height_lift
import Proofs.homogeneous_degree_poly
import Proofs.partial_deriv_polynomial_ops
import Proofs.truncation_endomorphism_height
import Proofs.resultant_map_commutes
import Proofs.power_basis_norm_eval
import Proofs.polynomial_eval_coprime
import Proofs.irreducible_resultant_nonzero
import Proofs.homogeneous_poly_scaling

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

theorem hilbert_irreducibility_degree_bound_homogeneous_height_bounds [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : smooth_homogeneous N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : analytic_growth_bounds F, h ∣ project_x (normalized_aeval G u v) (derivative (normalized_aeval G u v)) →
      h ∣ project_x (normalized_aeval G u v) (linear_combination_derivatives_root_height_bounds_3 (normalized_aeval G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := normalized_aeval G u v
  have hF : monic_homogeneous_degree_condition 1 N G' := homogeneous_poly_degree_divisibility hS.1 hc
  have hΔ : project_x G' (derivative G') ≠ 0 := resultant_with_derivative_nonzero hF.monic (irreducible_lift_under_condition hS hc)
  obtain ⟨j, hj, eval2_eq_upper_half⟩ := geodesic_deriv_exists hF hΔ (fun x y z hp => nonvanishing_lift_derivative hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have total_coeff_degree : (project_x G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      heights_valuations_kahler.resultant_is_homogeneous_root_height_bound_homogenization hF
  have h0 : h.totalDegree = 0 := by
    refine coprime_common_divisor_trivial total_coeff_degree hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [resultant_map_commutes_root_height_and_homogeneous_degree _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (norm_zero_iff_common_root_alg_closed (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact eval2_eq_upper_half x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
