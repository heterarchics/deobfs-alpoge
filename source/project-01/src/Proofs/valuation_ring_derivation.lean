import Proofs.valuation_automorphism_lift
import Proofs.transcendence_basis_embedding_2
set_option autoImplicit false
namespace derivation_approximation_framework.valuation_ring_derivation_automorphism

theorem valuation_ring_derivation_main_theorem (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (galois_fixed_matrix_entries : derivation_approximation_framework.valuation_ring_special_element_existence) (to_function : derivation_approximation_framework.main_height_theorem_statement) (fin : derivation_approximation_framework.exists_torsion_bound) : derivation_approximation_framework.span_commutes_with_embedding := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine from_avg ?_ fin to_function ge fr f f' main_result_6_2 valuation_extension_property_instance div_valuation_eq_one eta galois_fixed_matrix_entries
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => dvr_transcendence_basis_embedding.transcendence_basis_from_generic r.1 r.2 t, fun _ _ d d' => dvr_transcendence_basis_embedding.swap_sum_components j t d.dual d'.dual⟩
end derivation_approximation_framework.valuation_ring_derivation_automorphism
