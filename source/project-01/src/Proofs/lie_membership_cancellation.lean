import Proofs.transcendence_bounded_freeness_7
set_option autoImplicit false

namespace transcendence_bounded_freeness.asymptotic_height_bound
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section

theorem saturation_2 : measurable_choice := fun σ _ c h =>
  (σ.const_map_witt_vector_valuation_filtration_2 (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end transcendence_bounded_freeness.asymptotic_height_bound
