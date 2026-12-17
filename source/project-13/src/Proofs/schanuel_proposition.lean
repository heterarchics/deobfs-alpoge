import Proofs.algebraic_independence_bounding

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
open diophantine_approximation_height_bounds NumberField MvPolynomial Module

def main_sieve_estimate : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), independent_extension_on_complement T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    independent_extension_on_complement (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
