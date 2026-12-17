import Proofs.valuation_height_bounds_13
import Proofs.transcendence_basis_transfer_3
import Proofs.ultrafilter_valuation_compactness

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework.ultrafilter_valuation_compactness

theorem compact_set_of_matrices : valuation_height_framework.jordan_decomposition_limit := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => compactness_covering A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := to_function_integral (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (derivation_approximation_framework.height_one_le_derivation_approximation_framework _ O) (fun c m => derivation_approximation_framework.valuation_le_height (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (derivation_approximation_framework.valuation_le_sup_weight O y)⟩

end valuation_height_framework.ultrafilter_valuation_compactness
