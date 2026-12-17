module
public import Proofs.lseries_height_regulator

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def derivative_bound_conjecture_valuation_height_bounds_5_3 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ → ∀ Ω : ℝ,
      (Ω = real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def main_theorem_implication_chain_valuation_height_bounds_5_6 : Prop :=
  lfunction_is_hasse → local_root_bounds_and_continuity → derivative_bound_normalized → height_lower_bound_c4_c6 → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → derivative_bound_conjecture_valuation_height_bounds_5_3

def coefficient_bound_conjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), elliptic_cusp_form_setup W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def coefficient_bound_implication_chain : Prop :=
  lfunction_is_hasse → local_root_bounds_and_continuity → logarithmic_coefficient_bound_valuation_height_bounds_5_3 → period_lfunction_inequality_valuation_height_bounds_5_3 → norm_subconvexity_bound_valuation_height_bounds_5_3 →
    lattice_min_bound_by_height_valuation_height_bounds_5_2 → coefficient_bound_conjecture

open scoped Classical in
def height_reduction_conjecture : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, naive_height_limit (W.baseChange ℚ) (Q i) ≤ C * height_pairing_determinant (W.baseChange ℚ) P

def height_reduction_implication_chain : Prop :=
  weierstrass_curve_rational_point_bound → height_parallelogram_law → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → reduction_positive_definite_matrix → height_reduction_conjecture

open scoped Classical in
def canonical_height_properties : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ torsion_cardinality W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (naive_height_limit W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def real_period_normalization : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), period_pair_matches_invariants (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      real_archimedean_height_factor W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def period_formula_implication_chain_valuation_height_bounds_5_3 : Prop := weierstrass_p_surjectivity_and_fiber_structure → convolution_identity_for_eisenstein_series → real_period_normalization

open scoped Classical in
def main_subconvex_bound_statement : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    B = C * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def main_theorem_hypotheses_implication_valuation_height_bounds_5 : Prop :=
  lfunction_is_hasse → local_root_bounds_and_continuity → hasse_bound_local → conductor_divides_level_valuation_height_bounds_5_3 → logarithmic_coefficient_bound_valuation_height_bounds_5_3 → cusp_form_evaluation_bound →
    bounded_prime_not_dividing_valuation_height_bounds_5_3 → derivative_bound_normalized → szpiro_discriminant_bound → weierstrass_curve_rational_point_bound → uniform_bounded_torsion_finset_valuation_height_bounds_5_3 → height_lower_bound_valuation_height_bounds_5_3 →
      main_subconvex_bound_statement

def alternative_hypotheses_implication : Prop := abc_conjecture → main_subconvex_bound_statement ∧ height_reduction_conjecture

end valuation_height_bounds_4
