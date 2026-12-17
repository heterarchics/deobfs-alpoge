module

public import Proofs.sieve_jacket_construction
public import Proofs.probabilistic_independence_core

@[expose] public section

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem exists_nontrivial_element_zmod_p (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical exact (Infinite.exists_notMem_finset {0, 1}).imp fun _ _ => by simp_all
end entropy_decomposition_determinant.probabilistic_independence_bounds
