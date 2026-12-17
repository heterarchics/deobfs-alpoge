import Proofs.empty_module_15
import Proofs.empty_module_3
import Proofs.transcendence_degree_ideal
import Proofs.derivation_quotient_integral
import Proofs.aeval_shift_derivatives
import Proofs.finite_place_norm_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_chain_conjectures.v_condition_univ_linear_bound
open MvPolynomial NumberField Filter IntermediateField reduction_valuation_roth E291425
open bounded_polynomial_systems.algebraic_independence_bounding (main_estimates_and_descent)
theorem pderiv_aeval_sum_identity {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module bounded_polynomial_systems.algebraic_independence_bounding
end

variable {Ω : Type} [Field Ω]
theorem chain_property {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := pderiv_aeval_sum_identity ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

end height_chain_conjectures.v_condition_univ_linear_bound
