import Proofs.finite_set_galois_action

namespace axiom_bundle

open NumberField galois_stabilizer_arithmetic
variable {K : field_structure_def}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (stabilizer_of_intermediate_field K) M} {ρ' : Representation R (stabilizer_of_intermediate_field K) M'}
  {e : M →+ M' →+ Additive algebraic_closure_Q_galois_stabilizer_arithmeticˣ} {i : Γ →* stabilizer_of_intermediate_field K}
variable [NumberField K] [Finite M] {w : rule_entry K} {E : padic_data w}

theorem ramification_ge_two_finite {N : Subgroup (stabilizer_of_intermediate_field K)} (ho : finitely_generated_stabilizer N) :
    {w : rule_entry K | ∃ g, galois_ramification_condition w g ∧ g ∉ N}.Finite :=
  product_ideal_membership_ideal_membership_bounds.ramification_ge_two_finite ho

end

end axiom_bundle
