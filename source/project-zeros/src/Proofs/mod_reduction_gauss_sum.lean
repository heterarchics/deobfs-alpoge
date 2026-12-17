module
public import Proofs.mollifier_step_functions

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def mod_reduction_by_division {q : ℕ} (Ω v : ℕ) (X : product_finite_type → ZMod q) : product_finite_type → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end additive_combinatorics_sieve
