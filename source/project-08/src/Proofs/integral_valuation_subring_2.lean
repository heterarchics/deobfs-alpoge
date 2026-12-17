module
public import Proofs.integral_closure_valuation_transcendence
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main

namespace integral_via_valuation_subrings

theorem integral_over_smaller_subalgebra {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, valuation_subring_contains_base k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, h_vars_subset, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => h_vars_subset (isIntegral_algebraMap (x := c)))

end integral_via_valuation_subrings

theorem integral_closure_property_implies_opaque : integral_via_valuation_subrings := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (integral_via_valuation_subrings.integral_over_smaller_subalgebra hx).isAlgebraic

end bounded_height_framework.valuation_transcendence_main
