import Proofs.valuation_wronskian_bound_2
import Proofs.dual_derivations_transcendence_3
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement

theorem main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => derivation_determined_on_basis tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨witt_vector_derivations_nonzero tb h.dual, fun D' h' u => jacobian_multiplication_rule tb h'.dual E u⟩⟩

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
