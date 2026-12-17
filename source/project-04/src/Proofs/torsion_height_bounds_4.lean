import Proofs.periodic_point_bound

set_option autoImplicit false

namespace diophantine_height_inequalities
open height_comparison_framework

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def bounded_torsion_cardinality : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
    (∀ x ∈ T, dynamical_height f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def special_torsion_cardinality : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
    (∀ x ∈ T, is_periodic_point_height_comparison_framework f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def elliptic_curve_torsion_bound_diophantine_height_inequalities_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def height_lower_bound_diophantine_height_inequalities : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (x : Option K),
    ¬ is_periodic_point_height_comparison_framework f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ dynamical_height f x

end diophantine_height_inequalities
