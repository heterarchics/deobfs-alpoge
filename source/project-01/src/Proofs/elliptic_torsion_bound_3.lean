import Mathlib
import Proofs.normalized_log_height_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture

noncomputable section

def ten_to_1800 : ℝ := 10 ^ 1800

def one_hundred_eighty : ℝ := 180

def torsion_bound_conjecture_instance : Prop := torsion_bound_conjecture ten_to_1800 one_hundred_eighty

def conjecture_bound_elliptic_torsion_conjecture : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ has_rational_isogeny W → has_galois_stable_order W N →
        (N : ℝ) ≤ 6 * ten_to_1800 ^ 2 * (2 * one_hundred_eighty * (power_bound_property A B (Module.finrank ℚ K) : ℝ) ^ (nat_index_eq + 2)) ^ (2 * one_hundred_eighty)

theorem conjecture_from_hypotheses (hA : refined_torsion_bound_elliptic_torsion_conjecture) (hIE : torsion_bound_conjecture_instance) : conjecture_bound_elliptic_torsion_conjecture := by
  intro A B hA1 hU K _ _ W _ N homogeneous_component_mul_of_homogeneous hs
  exact hA A B ten_to_1800 one_hundred_eighty hA1 hU (by unfold ten_to_1800; exact one_le_pow₀ (by norm_num)) (by unfold one_hundred_eighty; norm_num) hIE K W N homogeneous_component_mul_of_homogeneous hs

end

end elliptic_torsion_conjecture
