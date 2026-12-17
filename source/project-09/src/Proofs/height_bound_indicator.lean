import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open Height

namespace indicator_selection

def indicator_fin2 {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem prod_select_indicator {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (indicator_fin2 u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [indicator_fin2]
  · intro t _ ht
    simp [indicator_fin2, ht]
  · simp

end indicator_selection

open indicator_selection in
theorem height_sum_bound_nonarchimedean_coefficient_bounds_2 : indicator_selection := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ indicator_fin2 := by
    funext u
    exact (prod_select_indicator z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ indicator_fin2) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
