import Proofs.valuation_wronskian_bound_2
import Proofs.transcendence_basis_replacement
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement

theorem tag_of : derivation_approximation_framework.uniform_bounded_property := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine finite_algebraic_tuple_valuation_bound (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
