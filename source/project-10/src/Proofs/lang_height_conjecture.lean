module
public import Proofs.elliptic_curve_height_2

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology

noncomputable def canonical_height_valuation_height_bounds_5_2 {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def lang_conjecture_height_bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ canonical_height_valuation_height_bounds_5_2 P

def lang_implication : Prop := strong_abc_with_radical → lang_conjecture_height_bound

def variable_change_additive_map_valuation_height_bounds_5_3 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def isogenous_curve_height_bound : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∃ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 ∧ no_high_power_divisibility A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(elliptic_curve_discriminant A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ elliptic_curve_points_type A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (weierstrass_curve_from_int A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def isogeny_to_height_implication : Prop := bounded_sixth_power_divisor → variable_change_additive_map_valuation_height_bounds_5_3 → isogenous_curve_height_bound

def height_shift_bounded : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def combined_height_bound_implication_valuation_height_bounds_5_2 : Prop :=
  canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → isogenous_curve_height_bound → height_axioms_bundle → height_shift_bounded → lang_conjecture_height_bound

theorem lang_conjecture_main (hL : implies_canonical_height_lower_bound_log_max) (hS : isogeny_to_height_implication)
    (hM : bounded_sixth_power_divisor) (hV : variable_change_additive_map_valuation_height_bounds_5_3) (hH : height_axioms_bundle)
    (hA : height_shift_bounded) (hC : combined_height_bound_implication_valuation_height_bounds_5_2) : lang_implication :=
  fun h_bound_10 ↦ hC (hL h_bound_10) (hS hM hV) hH hA

end valuation_height_bounds_4
