module
public import Proofs.cusp_form_integral_decay
public import Proofs.elliptic_curve_height_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def analytic_continuation_of_lseries (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def is_period_function {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def valid_params_structure {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ is_period_function f)

open scoped Classical in
noncomputable def naive_height_limit (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def height_pairing_determinant (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (naive_height_limit W (P i + P j) - naive_height_limit W (P i) - naive_height_limit W (P j)) / 2).det

open scoped Classical in
noncomputable def torsion_cardinality (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def iterated_deriv_regulator_bound : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
          height_pairing_determinant (W.baseChange ℚ) P

def denominator_bound_valuation_height_bounds_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def small_point_existence : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, naive_height_limit (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def height_lower_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ^ k ≤ height_pairing_determinant (W.baseChange ℚ) P

def main_consequence_bundle : Prop := abc_conjecture → iterated_deriv_regulator_bound ∧ denominator_bound_valuation_height_bounds_5 ∧ small_point_existence ∧ height_lower_bound_valuation_height_bounds_5_3

def mellin_lfunction_identity : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a →
    (∃ G, analytic_continuation_of_lseries a G) ∧ ∀ G, analytic_continuation_of_lseries a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def cusp_form_decay_bound_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def decay_implies_consequence_valuation_height_bounds_5_3 : Prop := fourier_series_integral_formula_valuation_height_bounds_5_3 → product_measure_concentration → sl2z_action_invariance_valuation_height_bounds_5_3 → norm_subconvexity_bound_valuation_height_bounds_5_3 → cusp_form_decay_bound_valuation_height_bounds_5_3

def gamma_inverse_growth_bound : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def Lfunction_polynomial_growth_bound : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → analytic_continuation_of_lseries a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def local_bound_bundle_valuation_height_bounds_5_3 : Prop := mellin_lfunction_identity → cusp_form_decay_bound_valuation_height_bounds_5_3 → gamma_inverse_growth_bound → Lfunction_polynomial_growth_bound

def local_nonvanishing_bound_valuation_height_bounds_5 : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def derivative_bound_normalized : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → coeffs_match_qexpansion f a → a 1 = 1 → divisor_bound_coefficients a → analytic_continuation_of_lseries a G →
    valid_params_structure f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def local_bound_M_power : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → coeffs_match_qexpansion f a → divisor_bound_coefficients a → analytic_continuation_of_lseries a G → is_period_function f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def local_bound_consequence : Prop := mellin_lfunction_identity → prime_power_epsilon_bounds → local_bound_M_power

def main_modular_form_implication_valuation_height_bounds_5_3 : Prop := Lfunction_polynomial_growth_bound → local_nonvanishing_bound_valuation_height_bounds_5 → local_bound_M_power → derivative_bound_normalized

def cusp_form_evaluation_bound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    hecke_recurrence W a → coeffs_match_qexpansion f a → analytic_continuation_of_lseries a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - hasse_count W l : ℤ) : ℂ) * G 1 = period_function a (γ • I) - period_function a I

def combined_modular_implication : Prop := mellin_lfunction_identity → cusp_form_analyticity → cusp_form_evaluation_bound

def bounded_prime_not_dividing_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def main_theorem_implication_chain_valuation_height_bounds_5_7 : Prop :=
  lfunction_is_hasse → local_root_bounds_and_continuity → hasse_bound_local → conductor_divides_level_valuation_height_bounds_5_3 → logarithmic_coefficient_bound_valuation_height_bounds_5_3 → cusp_form_evaluation_bound →
    bounded_prime_not_dividing_valuation_height_bounds_5_3 → derivative_bound_normalized → szpiro_discriminant_bound → denominator_bound_valuation_height_bounds_5

def reduction_positive_definite_matrix : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def weierstrass_curve_rational_point_bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ elliptic_curve_points_type A B), elliptic_curve_discriminant A B ≠ 0 ∧ no_high_power_divisibility A B ∧
      c * log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ≤ log_height_bound_valuation_height_bounds_5_3 A B ∧
      ∀ P, naive_height_limit (W.baseChange ℚ) P = canonical_height_valuation_height_bounds_5_3 (e P)

def rational_point_implication : Prop := bounded_sixth_power_divisor → canonical_height_convergence → weierstrass_curve_rational_point_bound

def lattice_to_modular_implication : Prop :=
  weierstrass_curve_rational_point_bound → height_parallelogram_law → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → reduction_positive_definite_matrix → height_lower_bound_valuation_height_bounds_5_3

def main_conclusion_implication_valuation_height_bounds_5 : Prop :=
  lfunction_is_hasse → local_root_bounds_and_continuity → conductor_divides_level_valuation_height_bounds_5_3 → derivative_bound_normalized → szpiro_discriminant_bound →
    weierstrass_curve_rational_point_bound → uniform_bounded_torsion_finset_valuation_height_bounds_5_3 → height_lower_bound_valuation_height_bounds_5_3 → iterated_deriv_regulator_bound

def final_implication_chain_valuation_height_bounds_5 : Prop :=
  iterated_deriv_regulator_bound → height_lower_bound_c4_c6 → weierstrass_curve_rational_point_bound → height_parallelogram_law → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → reduction_positive_definite_matrix →
    small_point_existence

end valuation_height_bounds_4
