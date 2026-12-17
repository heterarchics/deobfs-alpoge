module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_algebraic_independence
open NumberField Height

theorem is_height_bound_algebraic_independence : logheight_one_bound := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end bounded_height_framework_2.V.height_bound_algebraic_independence
