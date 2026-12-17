module
public import Proofs.sieve_truncation_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem flat_sequence.trunc_eq_additive_combinatorics_sieve {g : Parameters} {L : ℕ} (t : flat_sequence g L) : (t.trunc t.n).iterative_join = t.truncated_indicator_sum g.K := by
  funext m μ
  simp only [CoefficientData.iterative_join, flat_sequence.trunc, flat_sequence.truncated_indicator_sum, flat_sequence.min_remainder, flat_sequence.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.amf_construction i - t.amf_construction (i + L) <;> simp [h]

end additive_combinatorics_sieve
