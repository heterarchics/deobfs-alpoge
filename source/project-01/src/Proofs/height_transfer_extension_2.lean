import Proofs.valuation_wronskian_bound_2
import Proofs.transcendence_basis_transfer_5

set_option autoImplicit false
namespace derivation_approximation_framework.nonvanishing_rank_stop
theorem to_function : derivation_approximation_framework.main_height_theorem_statement := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := transcendence_basis_exists_field_embedding_algebraic_transfer fg
    have forall_measurable := approximation_implies_relation j hz fr.1 fr.2
    exact ⟨holds_commutation_under_algebra_map hg j hz forall_measurable fr.1, fun ι ψ h => safe_pair_index hg j hz forall_measurable h, fun F' L' _ _ _ _ _ _ j' s fr' => floor_div_unique hg j hz forall_measurable fr.1 j' s (approximation_implies_relation j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := transcendence_basis_exists_field_embedding_algebraic_transfer fg
    exact measurable_sigma_exists_fiber hz F
end derivation_approximation_framework.nonvanishing_rank_stop
