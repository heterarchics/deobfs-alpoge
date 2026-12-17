module
public import Proofs.diophantine_approx_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer

private theorem specialize_commutes_with_map_diophantine_approximation_main_4 {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem map_specialize_commute_diophantine_approximation_main_4_3 : map_specialize_commute_diophantine_approximation_main_4_2 := by
  refine ⟨?_, fun γ α R S _ _ f c g => specialize_commutes_with_map_diophantine_approximation_main_4 f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [constraint_polynomial_system_number_field_p_adic_transfer, map_rename, map_monomial]

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
