import Proofs.valuation_subring_cover
import Proofs.periodic_points_bound

noncomputable section

open Polynomial Function

namespace bounded_height_framework.partial_fraction_and_approximation_framework

open bounded_height_framework.V.extended_scheme_height_properties

structure special_polynomial_structure (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]) : Prop where
  deg : f.natDegree = d
  period : minimalPeriod (fun z => f.eval z) 0 = n
  one : f.eval 0 = 1
  gen : IntermediateField.adjoin k (Set.range f.coeff) = ⊤
  dim : has_transcendence_basis k K (d - 1)

def transcendence_basis_derivation_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  3 ≤ d → d + 2 ≤ n → special_polynomial_structure k d n f → satisfies_global_condition k K (d - 1)

def number_field_p_adic_transfer : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ n → n ≤ d + 1 → special_polynomial_structure k d n f →
    ∃ s : Fin (d - 1) → K, AlgebraicIndependent k s ∧ IntermediateField.adjoin k (Set.range s) = ⊤

def Exists : Prop := ∀ (k : Type) [Field k] [CharZero k] (d n : ℕ), 2 ≤ d → 2 ≤ n →
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (f : K[X]), special_polynomial_structure k d n f

def period_constraint_multivar_annihilator : Prop := ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    d + 2 ≤ minimalPeriod (fun z => f.eval z) x → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

def strong_nondegeneracy : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 1 ≤ n → n ≤ d + 1 →
  ∀ Ψ : MvPolynomial (Fin (d + 1)) F, (∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0) → 2 ≤ d → Ψ = 0

end bounded_height_framework.partial_fraction_and_approximation_framework
