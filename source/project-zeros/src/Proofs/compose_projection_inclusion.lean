module
public import Proofs.norm_coverage_conditions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def compose_projection_inclusion (p : place_type_measure_minkowski_constructions L) {w : main_construction_data_additive_combinatorics_sieve L} {N : ℕ} (Z : product_finite_type → vec_mod_q w.D N) : product_finite_type → algebraic_closure_zmod p.1.P :=
  fun o => p.1.ι (w.twisted_module_map 1 Z o)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
