module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def mod_reduction_by_division {q : ℕ} (Ω v : ℕ) (X : saturation_set → ZMod q) : saturation_set → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end additive_combinatorics_sieve
