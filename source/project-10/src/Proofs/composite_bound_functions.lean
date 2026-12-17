module
public import Proofs.cusp_form_integral_decay
public import Proofs.modular_independence
public import Proofs.derivative_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def c_n_definition (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def squared_c_at_odd (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def scaled_product_64 (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def composite_bound_function_valuation_height_bounds_5 : ℕ → ℕ := scaled_product_64 (squared_c_at_odd c_n_definition) c_n_definition

def constant_x : ℕ := 46176 ^ 3 + 7749120 ^ 2

def log_based_bound (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def scaled_log_bound_valuation_height_bounds_5 : ℕ := 60 * (16 * log_based_bound constant_x)

def polynomial_cusp_bound (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def composite_cusp_bound : ℕ → ℕ := polynomial_cusp_bound scaled_log_bound_valuation_height_bounds_5 composite_bound_function_valuation_height_bounds_5

def divisor_count_bound_property_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def fourier_coefficient_decay_property (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a → divisor_bound_coefficients a →
    ∀ Y : ℝ, 0 < Y → squared_norm_integral f (horizon_strip_region 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def cusp_form_norm_bound_property (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a → divisor_bound_coefficients a →
    peterson_norm_squared f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def modular_function_pair_property (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def injective_orbit_bound_property (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → has_q_expansion_meromorphic w →
    (∀ τ : ℍ, w (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def separating_pair_bound_property (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → has_q_expansion_meromorphic w → has_q_expansion_meromorphic w' →
    (∀ τ : ℍ, w (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w τ) → (∀ τ : ℍ, w' (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def bounded_distinct_cusp_orbits (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    hecke_recurrence W a → coeffs_match_qexpansion f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, period_function a (δ i • I) - period_function a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def existence_small_period_lattice_point (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    hecke_recurrence W a → coeffs_match_qexpansion f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L

def l_function_denominator_bound_with_conductor (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    elliptic_cusp_form_setup W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def l_function_denominator_bound_without_discriminant (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    elliptic_cusp_form_setup W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def main_conjecture_statement_valuation_height_bounds_5 : Prop := divisor_count_bound_property_valuation_height_bounds_5 c_n_definition

def conjecture_implies_sieve_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ C : ℕ → ℕ, fourier_series_integral_formula_valuation_height_bounds_5_3 → divisor_count_bound_property_valuation_height_bounds_5 C → fourier_coefficient_decay_property (squared_c_at_odd C)

def sieve_bound_implies_main_result : Prop :=
  ∀ S C : ℕ → ℕ, fourier_coefficient_decay_property S → product_measure_concentration → truncated_integral_inequality_valuation_height_bounds_5_3 → divisor_count_bound_property_valuation_height_bounds_5 C →
    cusp_form_norm_bound_property (scaled_product_64 S C)

def alternative_conjecture_statement_valuation_height_bounds_5 : Prop := modular_function_pair_property constant_x

def analytic_bound_for_m : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ log_based_bound C₁ * (M : ℝ) ^ 2 * log (2 * M)

def conjecture_implies_analytic_result_valuation_height_bounds_5_2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → analytic_coefficient_inequality → power_series_integer_combination → modular_function_pair_property C → meromorphic_factorization →
    sl2z_action_upper_half_plane → analytic_bound_for_m → injective_orbit_bound_property (log_based_bound C)

def analytic_to_arithmetic_transfer_valuation_height_bounds_5_3 : Prop := ∀ C : ℕ, injective_orbit_bound_property C → separating_pair_bound_property C

def arithmetic_to_orbit_bound : Prop :=
  ∀ C : ℕ, separating_pair_bound_property C → eisenstein_separating_property_valuation_height_bounds_5_3 → sl2z_coprime_bounds → weierstrass_sigma_properties → q_series_convergence_property_valuation_height_bounds_5_4 →
    cusp_form_analyticity → bounded_distinct_cusp_orbits (16 * C)

def orbit_bound_to_lattice_existence : Prop :=
  ∀ C : ℕ, bounded_distinct_cusp_orbits C → cusp_form_multiplier_property_valuation_height_bounds_5_3 → cusp_form_analyticity → existence_small_period_lattice_point (60 * C)

def lattice_existence_to_lfunction_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), lfunction_is_hasse → local_root_bounds_and_continuity → existence_small_period_lattice_point c → period_lfunction_inequality_valuation_height_bounds_5_3 →
    cusp_form_norm_bound_property P → lattice_min_bound_by_height_valuation_height_bounds_5_2 → l_function_denominator_bound_with_conductor (polynomial_cusp_bound c P)

end valuation_height_bounds_4
