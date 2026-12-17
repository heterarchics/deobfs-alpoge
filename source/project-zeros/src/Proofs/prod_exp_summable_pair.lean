module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open Complex

theorem has_prod_exp_summable_pair {α : Type} (f : α × ℕ → ℂ) (hf : Summable f) :
    HasProd (fun a => Complex.exp (∑' j, f (a, j))) (Complex.exp (∑' x, f x)) := by
  exact (hf.hasSum.prod_fiberwise fun a => (hf.prod_factor a).hasSum).cexp

end spectral_character_approximation.galois_l_function
