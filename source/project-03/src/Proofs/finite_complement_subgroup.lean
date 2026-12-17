import Proofs.finite_set_galois_action

namespace kz_exponential_property

open NumberField galois_stabilizer_arithmetic
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (stabilizer_of_intermediate_field K) M} {ρ' : Representation R (stabilizer_of_intermediate_field K) M'}
  {e : M →+ M' →+ Additive algebraic_closure_Q_galois_stabilizer_arithmeticˣ} {i : Γ →* stabilizer_of_intermediate_field K}
variable [NumberField K] [Finite M] {w : rule_entry K} {E : padic_data w}

theorem finite_set_outside_subgroup {N : Subgroup (stabilizer_of_intermediate_field K)} (ho : finitely_generated_stabilizer N) :
    {w : rule_entry K | ∃ g, galois_ramification_condition w g ∧ g ∉ N}.Finite :=
  product_ideal_membership_ideal_membership_bounds.finite_set_outside_subgroup ho

end

end kz_exponential_property
