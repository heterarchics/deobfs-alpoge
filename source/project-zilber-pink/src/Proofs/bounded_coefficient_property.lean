import Proofs.diophantine_approximation_bounds_3
import Proofs.modular_forms_vanishing

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic
def main_claim_30 (F : ℕ → ℕ) := uniform_property_wrapper F fun D R b => ∀ x ∈ D.X, ∀ a : vec_2 D.n ℤ, transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat a) → (∀ i, |a i| ≤ R) → ∃ G q m, lie_adjugation_intertwining.adjoin_element_structure D a b G q m
end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
