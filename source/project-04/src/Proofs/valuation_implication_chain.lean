import Proofs.valuation_ring_extension
import Proofs.transcendence_basis_valuation_2
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_transcendence_basis

theorem main_implication_chain_proof_valuation_transcendence_basis_3 : derivation_approximation_framework.main_implication_chain_derivation_approximation_framework_5 := fun valuation_extension_property_instance sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg monomial_eval_polynomial_representation_degree monomial_weight sj lo c r gt =>
  valuation_extension_property_via_adjoin φ sj c valuation_extension_property_instance sub down lift fg monomial_eval_polynomial_representation_degree monomial_weight lo r gt
theorem secondary_implication_proof : derivation_approximation_framework.secondary_implication_derivation_approximation_framework_3 := by
  intro sub valuation_extension_property_via_adjoin k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ specialized_dimension gt
  obtain ⟨-, n, w, -, -, -, place_log_bound, -⟩ := id gt
  obtain ⟨u, y, bu, monomial_weight⟩ := transcendence_degree_one_non_degeneracy φ sj c lo tr ht specialized_dimension place_log_bound
  exact valuation_extension_property_via_adjoin k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu monomial_weight sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end derivation_approximation_framework.valuation_transcendence_basis
