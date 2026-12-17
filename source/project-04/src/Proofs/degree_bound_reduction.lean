import Proofs.homogeneous_system_transcendence

namespace reduction_valuation_roth
open E291425

def normalization_structure : Prop := ∀ (N d : ℕ) (f : homogeneous_triple_with_trivial_zero N d), 2 ≤ d → ∀ x : Fin (N + 1) → dual_algebraic_closure_Q, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q), all_homogeneous_derivation_conductor_valuation W → is_arithmetic_progression_set (f.vanishing_iterate_set x W)

end reduction_valuation_roth
