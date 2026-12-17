module

public import Proofs.weighted_objective_case_split
public import Proofs.agreement_on_index_sets
import Proofs.step_function_valuation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {I : Finset Nat_index_type} {E : Finset ℝ}

theorem renaming_preserves_validity {x : path_x Nat_index_type} (hx : modular_action_structure I E x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)}
    (hg : Renaming g I) : modular_action_structure I E (x.move g) := by
  obtain ⟨hc, hi⟩ := step_function_valuation.step_function_rename_step_function_valuation_3 ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [path_x.move, hx.2.2.2 s t hs hst hE]

theorem addition_preserves_validity {x x' : path_x Nat_index_type} (hx : modular_action_structure I E x) (hx' : modular_action_structure I E x') :
    modular_action_structure I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ step_function_valuation.step_function_add_union_I ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [path_x.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
