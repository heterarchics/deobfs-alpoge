module
public import Proofs.graded_complex_homotopy

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

universe u

theorem flat_implies_projective_finite_graded_flatness_complex_3 : module_free_finite_implies_flat_implies_projective.{u} := by
  intro h_generic ι B _ _ _ C d _
  have : Module.Finite B (C.span_power 0 d) := (h_generic ι B C 0 d).2
  have : Module.FinitePresentation B (C.adjusted_value d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
