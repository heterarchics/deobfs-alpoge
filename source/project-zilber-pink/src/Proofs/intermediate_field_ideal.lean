import Mathlib
import Proofs.transcendence_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.C

open MvPolynomial
open roth_type_height_bounds (height_of_evaluation)

noncomputable section

def domain_transfer_to : Prop :=
  ∀ (n : ℕ) (kappa_injective : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic kappa_injective z → z ∈ kappa_injective) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap kappa_injective ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) kappa_injective →ₐ[kappa_injective] ℂ))).IsPrime ∧
    ideal_geometry_conjectures.ideal_transcendence_degree (Ideal.map (MvPolynomial.map (algebraMap kappa_injective ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) kappa_injective →ₐ[kappa_injective] ℂ))) = height_of_evaluation kappa_injective ξ

end

end transcendence_approximation_main.C
