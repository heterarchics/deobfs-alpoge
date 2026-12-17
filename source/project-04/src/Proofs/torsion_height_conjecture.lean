import Proofs.periodic_point_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

def torsion_point_bound_conjecture : Prop :=
  growth_param_conditions 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def polynomial_height_bound_conjecture (de : ℕ) : Prop :=
  2 ≤ de → growth_param_conditions de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (x : Option K),
    ¬ is_periodic_point_height_comparison_framework f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ dynamical_height f x

end height_comparison_framework
