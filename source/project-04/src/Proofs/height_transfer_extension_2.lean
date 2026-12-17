import Proofs.valuation_wronskian_bound_2
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
namespace derivation_approximation_framework.nonvanishing_rank_stop
theorem to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := transcendence_basis_exists_field_embedding_algebraic_transfer fg
    have independent_2 := algebraic_independent_composed_transcendence j hz fr.1 fr.2
    exact ⟨property_transfer_to_module hg j hz independent_2 fr.1, fun ι ψ h => safe_pair_index hg j hz independent_2 h, fun F' L' _ _ _ _ _ _ j' s fr' => floor_div_unique hg j hz independent_2 fr.1 j' s (algebraic_independent_composed_transcendence j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := transcendence_basis_exists_field_embedding_algebraic_transfer fg
    exact transcendence_degree_preservation hz F
end derivation_approximation_framework.nonvanishing_rank_stop
