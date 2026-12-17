module
public import Proofs.abc_conjecture_fermat

@[expose] public section

namespace valuation_height_bounds_3

theorem curve_height_bound_by_discriminant : main_implies_conclusion_a := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ exists_orthogonal_nilpotent_element => le_trans ?_ (hC W hΔ exists_orthogonal_nilpotent_element)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end valuation_height_bounds_3
