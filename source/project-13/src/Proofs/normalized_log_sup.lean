import Proofs.ultrafilter_periodic_height

section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound
open Module Real NumberField Matrix diophantine_approximation_height_bounds
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace subadditive_monotone_functional
variable (g : subadditive_monotone_functional K n)
def conductor_sum (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end subadditive_monotone_functional

end bounded_height_framework.periodic_points_height_bound
