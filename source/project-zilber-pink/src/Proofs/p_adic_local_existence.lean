import Proofs.approximation_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix
def local_existence_condition_p_adic_valuation_galois_2 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : triplet_structure e) b x h k x' h' k' Y,
  P.a ∈ unit_approximation_set D p 3 → uniformly_for_all_pairs a P x h k → approx_pair_polynomial_approximation_bounds_2 P P' → period_domain_seminorm_axiom_bundle P' h' b → ideal_congruence_condition a (Ideal.span {(p : e.W)}) x x' Y → weight_condition_and_lattice_diff e.H ⊤ k' →
  strict_weight_vanishing e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ unit_approximation_set D p 3 ∧ p_adic_approximation_p_adic_valuation_galois_2 (3 * M ^ 2) P.a Q.a ∧ uniformly_for_all_pairs a Q x' h' k'

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
