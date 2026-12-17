import Proofs.derivation_kahler_transfer

namespace bounded_height_framework_2.schneider_transcendence_height

theorem main_theorem_implication_asserted : derivation_witness_decomposition := by
  intro hR k K _ _ _ _ O E p τ T hk hτ
  exact formal_smoothness_dual_derivations.valuation_wronskian_maximization (L := AlgebraicClosure K) hR O E τ T hk hτ

end bounded_height_framework_2.schneider_transcendence_height
