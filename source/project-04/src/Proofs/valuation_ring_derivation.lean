import Proofs.valuation_automorphism_lift
import Proofs.transcendence_basis_embedding
set_option autoImplicit false
namespace derivation_approximation_framework.valuation_ring_derivation_automorphism

theorem valuation_ring_derivation_main_theorem (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (fin : derivation_approximation_framework.inductive_step_over_Q) : derivation_approximation_framework.span_commutes_with_embedding := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine rank_bound_induction ?_ fin to_function ge fr f f' lifted_char_poly_eval valuation_extension_property_instance derivation_valuation_dichotomy eta exists_polynomial_extending_derivations
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => dvr_transcendence_basis_embedding.basis_2 r.1 r.2 t, fun _ _ d d' => dvr_transcendence_basis_embedding.swap_sum_components j t d.dual d'.dual⟩
end derivation_approximation_framework.valuation_ring_derivation_automorphism
