module
public import Proofs.rat_integral_functional
public import Proofs.matrix_map_height
public import Proofs.bracket_decomposition_multiplicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

variable (ν : h.geometric_data) (s : Finset (place_type_measure_minkowski_constructions L)) (u : ∀ p : place_type_measure_minkowski_constructions L, (h.A.res p.1.P).M.F)

theorem uniform_measure_on_symmetric_interval : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.joint_deficiency_lower_bound supported_by_K_only := by
  exact height_step_function.uniform_measure_on_symmetric_interval h

end masking_structure

end additive_combinatorics_sieve.Field
