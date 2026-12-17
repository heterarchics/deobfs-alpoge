module
public import Proofs.frobenius_lift_filtration
public import Proofs.poly_coeff_height_defs

@[expose] public section

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def hilbert_wire_inequality : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], iterated_max_product S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : computable_with_exp_bound K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ iterated_max_product S N₁ ∧ map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
