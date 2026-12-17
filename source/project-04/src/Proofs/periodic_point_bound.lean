import Proofs.coprime_pair_dynamical_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

def is_periodic_point_height_comparison_framework {K : Type} [Field K] {de : ℕ} (f : coprime_homogeneous_pair K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.base_tag_true^[n] (option_to_vector x) = c • f.base_tag_true^[m] (option_to_vector x)

def bounded_periodic_points_conjecture_height_comparison_framework (de : ℕ) : Prop :=
  2 ≤ de → growth_param_conditions de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
        (∀ x ∈ T, is_periodic_point_height_comparison_framework f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end height_comparison_framework
