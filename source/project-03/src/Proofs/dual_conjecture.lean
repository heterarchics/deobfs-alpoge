module
public import Proofs.kaehler_differential_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open NumberField Module smooth_frame_approximation_height_bounds

def dual_existence_vanishing : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
  (m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim), m.place_good_condition → ∃ h : ℝ, m.adjusted_height = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (base_change_transfer K A.functionField_abelian_scheme_morphisms fun L' K' _ _ _ _ _ =>
      height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H) → h ≤ H

end bounded_height_framework.gaussian_theta_transformations.Dual
