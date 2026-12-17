module

public import Proofs.jacket_nilpotence
public import Proofs.core_morphism_isometry

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem exists_nontrivial_element_zmod_alg_closure (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
