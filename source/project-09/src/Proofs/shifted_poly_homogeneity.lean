import Proofs.shifted_poly_evaluation
import Proofs.weighted_homogeneity_aeval

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial

theorem homogeneity_of_evaluated_shifted_polynomial : homogeneity_property_main_development := by
  intro F τ _ Λ s z q y b a
  classical
  unfold log_deriv_pairing
  convert effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.weighted_homogeneous_aeval_preserves_homogeneity (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
