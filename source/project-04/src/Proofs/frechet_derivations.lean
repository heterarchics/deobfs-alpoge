import Proofs.valuation_wronskian_bound_2
import Proofs.valuation_algebraic_independence
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open IntermediateField Set

theorem shift_deriv (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework := by
  intro k K _ _ _ _ fg σ _ _ O u i δ monomial_weight un derivation_value_valuation_bound
  obtain ⟨θ, χ, top, cylinder_indicator⟩ := (exists_polynomial_extending_derivations k K fg σ O u i monomial_weight).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ cylinder_indicator (by
    rintro _ ⟨a, rfl⟩ o
    exact finset_membership_weight monomial_weight.2.1 monomial_weight.2.2 un.1 δ (fun c => derivation_value_valuation_bound _ (Or.inl ⟨c, rfl⟩) (coefficients_in_ring_of_integers monomial_weight.2.2 c))
      (fun j => derivation_value_valuation_bound _ (Or.inr ⟨j, rfl⟩) (u_in_ring_of_integers monomial_weight.2.1 monomial_weight.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
