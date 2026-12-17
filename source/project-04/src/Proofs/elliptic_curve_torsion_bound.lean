import Mathlib
import Proofs.normalized_log_height_2
import Proofs.elliptic_torsion_bound_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture

noncomputable section

def height_bound_hypothesis_elliptic_torsion_conjecture (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    abs_log_height t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + normalized_log_height_elliptic_torsion_conjecture F t + normalized_log_discriminant_elliptic_torsion_conjecture F)

def elliptic_curve_torsion_bound_elliptic_torsion_conjecture : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], height_bound_hypothesis_elliptic_torsion_conjecture (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), has_galois_stable_order W N →
        N ≤ explicit_torsion_bound A B (Module.finrank ℚ K) ^ large_exponent_constant ∨
          abs_log_height W.j ≤ (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) ^ large_exponent_constant * Real.log (6 * N)

def non_cM_curve_bound : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → torsion_bound_conjecture c κ →
    ∀ (K : Type) [Field K] [NumberField K], height_bound_hypothesis_elliptic_torsion_conjecture (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ has_rational_isogeny W → has_galois_stable_order W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) ^ (large_exponent_constant + 2)) ^ (2 * κ)

def main_bound_proposition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], height_bound_hypothesis_elliptic_torsion_conjecture (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ has_rational_isogeny W → has_galois_stable_order W N →
        (N : ℝ) ≤ 6 * ten_to_1800 ^ 2 * (2 * one_hundred_eighty * (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) ^ (large_exponent_constant + 2)) ^ (2 * one_hundred_eighty)

theorem condition_implies_bound_hypothesis {A : ℝ} {B : ℕ} (h : height_bound_property_elliptic_torsion_conjecture A B) (D : ℕ) : height_bound_hypothesis_elliptic_torsion_conjecture D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem hypothesis_implies_conclusion_1 (h : elliptic_curve_torsion_bound_elliptic_torsion_conjecture) : torsion_bound_dichotomy_elliptic_torsion_conjecture := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (condition_implies_bound_hypothesis hU _) W N hs

theorem hypothesis_implies_conclusion_2 (h : non_cM_curve_bound) : refined_torsion_bound_elliptic_torsion_conjecture := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N preservation hs
  exact h A B c κ hA hc hκ hIE K (condition_implies_bound_hypothesis hU _) W N preservation hs

theorem main_prop_implies_result (h : main_bound_proposition) : conjecture_bound_elliptic_torsion_conjecture := by
  intro A B hA hU K _ _ W _ N preservation hs
  exact h A B hA K (condition_implies_bound_hypothesis hU _) W N preservation hs

end

end elliptic_torsion_conjecture
