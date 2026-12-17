module

public import Proofs.unipotent_matrix_lemmas
public import Proofs.eigenvector_trace_anticommutation
public import Proofs.gl2_subgroup_dichotomy_2

@[expose] public section

namespace valuation_height_bounds_4

open scoped MatrixGroups

theorem gl2_subgroup_trichotomy_valuation_height_bounds_5 (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases subgroup_order_dvd_p_dichotomy G hp with boolean_component_weight | sl_condition
    · exact Or.inr (Or.inr (eigenvector_implies_trace_zero_anticommutation boolean_component_weight))
    · exact Or.inl sl_condition
  · rcases gl2_subgroup_dichotomy p G hp with ⟨J, left_kernel_of_one_minus_eps, det_bound_divisibility, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => det_bound_divisibility (by simp [h]), left_kernel_of_one_minus_eps, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end valuation_height_bounds_4
