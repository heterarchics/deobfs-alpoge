module
public import Proofs.rat_integral_functional

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.height_step_function
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def Z_F_family (ν : h.geometric_data) (s : Finset (place_type_measure_minkowski_constructions L)) (u : ∀ p : place_type_measure_minkowski_constructions L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.normalized_degree S + ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red S)) (u p)

end additive_combinatorics_sieve.Field.height_step_function
