module
public import Proofs.gaussian_theta_height_2

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial bounded_height_framework_2.gaussian_theta_transformations

def frame_integral_dependence : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (dimension_formula_g g * (q.natDegree - i))) ∧
      ∀ τ, symmetric_positive_definite_complex_matrix τ →
        (q.map (aeval (R := ℚ) (theta_series_zero_linear_term M τ)).toRingHom).eval (extended_frame_determinant M τ f) = 0

def frame_integral_dependence_implies_lifting : Prop :=
  frame_integral_dependence → uniform_frame_lifting_existence

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
