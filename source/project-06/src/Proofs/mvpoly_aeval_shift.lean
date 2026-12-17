module
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace valuation_height_bounds_3

theorem mvpolynomial_aeval_shift_eval {σ K : Type*} [CommRing K] (x₀ t : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.eval t
        (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (x₀ k)) P) =
      MvPolynomial.eval (t + x₀) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

end valuation_height_bounds_3
