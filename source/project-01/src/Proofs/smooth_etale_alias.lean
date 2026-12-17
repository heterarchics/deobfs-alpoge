module
public import Proofs.smooth_etale_criterion

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_formally_etale_criteria

open IsLocalRing

public theorem alias_of_smooth_formally_etale_criteria : separable_residue_via_smooth_presentation := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := h x
  have aeval_homogeneous_scaling_independence_valuation : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have bounded_integral_power_and_root : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [aeval_homogeneous_scaling_independence_valuation, IsLocalRing.residue_eq_zero_iff]; exact zero_character_bounded_denominator
  have fderiv_of_smooth_map_differentiable : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, aeval_homogeneous_scaling_independence_valuation, IsLocalRing.residue_ne_zero_iff_isUnit]; exact integral_valued_implies_bounded_denominator
  have kernel_nonzero : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at fderiv_of_smooth_map_differentiable; exact fderiv_of_smooth_map_differentiable rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, kernel_nonzero, bounded_integral_power_and_root⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) bounded_integral_power_and_root
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => fderiv_of_smooth_map_differentiable ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_formally_etale_criteria
