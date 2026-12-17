module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities
public import Proofs.bracket_decomposition_multiplicity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

variable (ν : h.geometric_data) (s : Finset (transcendental_witness L)) (u : ∀ p : transcendental_witness L, (h.A.res p.1.P).M.F)

theorem uniform_measure_on_symmetric_interval : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.triangle_and_distance_bounds supported_by_K_only := by
  exact height_step_function.uniform_measure_on_symmetric_interval h

end masking_structure

end additive_combinatorics_sieve.Field
