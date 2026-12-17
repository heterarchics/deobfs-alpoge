import Proofs.metric_sublattice_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace embedding_preservation

variable (A : masking_structure)

theorem step_commutes_with_embedding (y : A.A₀.M.F) (a : ℝ) : (A.B.filter_from_extension y).step a = A.B.ext (y.step a) := rfl

theorem embedding_preserves_condition {y : A.A₀.M.F} (hy : A.A₀.finite_step_range_condition y) : A.finite_step_range_condition (A.B.filter_from_extension y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [step_commutes_with_embedding]
    exact A.B.ext_preserves_closure _ (hy.2 a)

theorem embedding_preserves_relation_R {y : A.A₀.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.B.filter_from_extension y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps A.B.ext A.B.log_cubed_ext_eq)⟩

theorem degree_compatibility {y : A.A₀.M.F} (hy : A.A₀.finite_step_range_condition y) : A.D (A.B.filter_from_extension y) = A.d₀.D y := by
  simp only [masking_structure.D, entropy_structure.D, masking_structure.degree_2, step_commutes_with_embedding]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.deg_ext_eq_deg _ (hy.2 a))

end embedding_preservation

theorem base_point_scale_property_holds : embedding_preservation := fun A _ _ hy h =>
  ⟨embedding_preservation.embedding_preserves_condition A hy, embedding_preservation.embedding_preserves_relation_R A h, (embedding_preservation.degree_compatibility A hy).le⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
