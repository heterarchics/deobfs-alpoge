module
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.height_step_function
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def Z_F_family (ν : h.geometric_data) (s : Finset (transcendental_witness L)) (u : ∀ p : transcendental_witness L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.normalized_degree S + ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.limit_under_at_top_def ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).conjugate_tau S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((h.res p).red S)) (u p)

end additive_combinatorics_sieve.Field.height_step_function
