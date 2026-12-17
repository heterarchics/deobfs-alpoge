import Proofs.derivation_eigenspace_decomposition
import Proofs.derivation_transcendental_adjoin

set_option autoImplicit false
namespace derivation_approximation_framework.derivation_vanishing_ideal

theorem to_int_finsupp (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (rat : derivation_approximation_framework.eventually_prime_field_condition) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) : derivation_approximation_framework.derivation_matrix_scalar := by
  intro F K _ _ _ _ r ψ B μ δ gt property_transfer_to_module li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := exists_derivation_extending j fr.1 δ
  exact trivial_map_with_valuation j fr.1 ((to_function.1 F (AlgebraicClosure F) L K j gt.1 property_transfer_to_module fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, main_conclusion_quotients_generate_valuation_conditions⟩ => transcendental_adjoin_proper j sub rat gt fr.1 K₀ t tr main_conclusion_quotients_generate_valuation_conditions

end derivation_approximation_framework.derivation_vanishing_ideal
