import Proofs.submodule_rank_pair_property
import Proofs.norm_submodule_invariant

namespace bounded_height_framework.reduced_basis_valuation.Pair

theorem pair_prop_1_implication_proof : base_implies_target_d := by
  intro hA
  unfold is_data_bundle
  intro L Ω _ _ _ t hB V _ _ ν W hν
  have := norm_invariant_submodule_bounds.bounded_height_implies_finite_dim hν
  exact ⟨fun a ε hε ha hW => norm_invariant_submodule_bounds.exists_spectral_decomp hε ha hW,
    fun ν' a hν' hle hN => norm_invariant_submodule_bounds.norm_invariant_monotone_dominance hA hB hν hν' hle hN,
    fun a h => norm_invariant_submodule_bounds.optimal_center_energy_bound hA hB hν h, norm_invariant_submodule_bounds.norm_bot_eq_zero hA hB ν⟩

end bounded_height_framework.reduced_basis_valuation.Pair
