import Proofs.iterated_power_tower
import Proofs.galois_descent_vanishing_transfer

set_option autoImplicit false
namespace approximation_growth_bounds.Q
open MvPolynomial matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

def algebraic_dependence_transfer_algebraic_dependence_transfer_2 : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), growth_param_conditions R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ integer_matrix_properties P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, integer_matrix_properties f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def diophantine_finite_zero_set_consequence : Prop := number_theoretic_transfer.h_zero_set_characterization → algebraic_dependence_transfer_algebraic_dependence_transfer_2 → main_estimate_from_conditions

end approximation_growth_bounds.Q
