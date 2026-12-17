import Proofs.localization_subalgebra
import Proofs.schneider_transcendence_height

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K}

def delta_structure.repackage_diophantine_tuple (Δ : delta_structure X) : schneider_transcendence_height.delta_structure X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.system_positive_at_index, Δ.homogeneous, Δ.proper⟩

theorem delta_structure.eval_equiv_repackaged (Δ : delta_structure X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.delta_solution_property m τ f ↔ Δ.repackage_diophantine_tuple.delta_solution_property m τ f := Iff.rfl

end bounded_height_framework.height_valuation_transfer
