import Mathlib
import Proofs.transcendence_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.C

open MvPolynomial
open roth_type_height_bounds (specialized_dimension)

noncomputable section

def transfer_to_algebraically_closed_field : Prop :=
  ∀ (n : ℕ) (var_index_eq : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic var_index_eq z → z ∈ var_index_eq) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap var_index_eq ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) var_index_eq →ₐ[var_index_eq] ℂ))).IsPrime ∧
    ideal_geometry_conjectures.ideal_transcendence_degree (Ideal.map (MvPolynomial.map (algebraMap var_index_eq ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) var_index_eq →ₐ[var_index_eq] ℂ))) = specialized_dimension var_index_eq ξ

end

end transcendence_approximation_main.C
