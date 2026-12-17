module
public import Proofs.witt_kahler_differential
public import Proofs.height_reduction_few_roots

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.height_bound_implication_chain
open bounded_height_framework.valuation_transcendence_main

def prop_forall_n_implies : Prop := basis_with_valuation_existence → basis_properties_conjecture → ∀ n, schanuel_bounded_degree_condition n → existence_of_special_polynomials n

def universal_property_prop : Prop := ∀ n, schanuel_bounded_degree_condition n → implies_height_reduction_height_bound_conjecture_chain_3 n

end bounded_height_framework.valuation_transcendence_main.height_bound_implication_chain
