module
public import Proofs.norm_coverage_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def compose_projection_inclusion (p : transcendental_witness L) {w : main_construction_data_additive_combinatorics_sieve L} {N : ℕ} (Z : saturation_set → uniform_ball w.D N) : saturation_set → algebraic_closure_zmod p.1.P :=
  fun o => p.1.ι (w.twisted_module_map 1 Z o)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
