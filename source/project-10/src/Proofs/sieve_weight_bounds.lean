module
public import Proofs.tower_exponent_bounds
public import Proofs.explicit_septic_bound
public import Proofs.elliptic_height_bounds
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def constant_128 : ℕ := 128

def sieve_weight_formula (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def sieve_error_term_def (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def explicit_bound_coefficient (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def scaled_s_function (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def power_factor (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def combined_bound_valuation_height_bounds_5_4 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + sieve_error_term_def C P R t r k n + explicit_bound_coefficient m l C P n

def scaled_discriminant_bound (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def scaled_s_bound (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def k_height_function (K : ℕ → ℕ) : ℕ → ℕ := sieve_weight_formula (combined_bound_valuation_height_bounds_5_2 (K 49)) constant_128

def k_combined_bound_fn (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  sieve_error_term_def specialized_bound_function (quadratic_bound_K K) (k_height_function K) (quadratic_bound_valuation_height_bounds_5 (K 49))

def k_explicit_bound (K : ℕ → ℕ) : ℕ → ℕ :=
  explicit_bound_coefficient scaled_log_bound_valuation_height_bounds_5 constant_2_pow_26 specialized_bound_function (quadratic_bound_K K)

def k_scaled_s_fn (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  scaled_s_function (k_combined_bound_fn K) (combined_bound_valuation_height_bounds_5_2 (K 49))

def k_power_factor (K : ℕ → ℕ) : ℕ → ℕ := power_factor (combined_bound_valuation_height_bounds_5_2 (K 49))

def k_combined_bound_full (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combined_bound_valuation_height_bounds_5_4 scaled_log_bound_valuation_height_bounds_5 constant_2_pow_26 specialized_bound_function (quadratic_bound_K K) (k_height_function K)
    (quadratic_bound_valuation_height_bounds_5 (K 49))

def k_scaled_disc_bound (K : ℕ → ℕ) : ℕ → ℕ := scaled_discriminant_bound (bound_from_K_valuation_height_bounds_5 K)

def k_scaled_s_bound (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := scaled_s_bound (k_combined_bound_fn K)

open scoped Classical in
def height_bound_exists_valuation_height_bounds_5 (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ elliptic_curve_points_type A B), elliptic_curve_discriminant A B ≠ 0 ∧ no_high_power_divisibility A B ∧
      log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ≤ C * log_height_bound_valuation_height_bounds_5_3 A B ∧
      ∀ P, naive_height_limit (W.baseChange ℚ) P = canonical_height_valuation_height_bounds_5_3 (e P)

open scoped Classical in
def linear_independent_height_bound_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * height_pairing_determinant (W.baseChange ℚ) P

open scoped Classical in
def derivative_bound_with_period_pair (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P

def lvalue_denominator_bound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def point_height_reduction (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, naive_height_limit (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def point_height_reduction_no_level (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, naive_height_limit (W.baseChange ℚ) (Q i) ≤ C k * height_pairing_determinant (W.baseChange ℚ) P

open scoped Classical in
def combined_derivative_and_denominator_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
    B = C r k n * (curve_radical_bound W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def lfunction_special_value_bound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), elliptic_cusp_form_setup W L f ∧
      curve_radical_bound W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * curve_radical_bound W ∧ 1 ≤ c ∧
      period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (curve_radical_bound W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def derivative_bound_no_level (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → minimal_discriminant W →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (curve_radical_bound W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P

def main_consequence_set_one : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) →
    derivative_bound_with_period_pair (k_combined_bound_fn K) ∧ lvalue_denominator_bound (k_explicit_bound K) ∧
      point_height_reduction (k_scaled_s_fn K) ∧ linear_independent_height_bound_valuation_height_bounds_5 (k_height_function K)

def main_consequence_set_two : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) →
    combined_derivative_and_denominator_bound (k_combined_bound_full K) ∧ point_height_reduction_no_level (k_power_factor K)

def main_consequence_set_three : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → exists_cusp_form_matching_Lfunction →
    lfunction_special_value_bound (k_scaled_disc_bound K) ∧ derivative_bound_no_level (k_scaled_s_bound K)

def conditional_main_result_valuation_height_bounds_5 : Prop := bounded_sixth_power_divisor → canonical_height_convergence → height_bound_exists_valuation_height_bounds_5 constant_128

def level_dependent_point_reduction : Prop :=
  ∀ d s : ℕ, height_bound_exists_valuation_height_bounds_5 s → height_parallelogram_law → canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (d : ℝ)) → reduction_positive_definite_matrix →
    linear_independent_height_bound_valuation_height_bounds_5 (sieve_weight_formula d s)

def derivative_bound_from_components : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), lfunction_is_hasse → local_root_bounds_and_continuity →
    conductor_divides_level_valuation_height_bounds_5_3 → derivative_lfunction_bound C → weierstrass_period_lower_bound_valuation_height_bounds_5 P → height_bound_exists_valuation_height_bounds_5 s →
    torsion_subgroup_bounded t → linear_independent_height_bound_valuation_height_bounds_5 R → derivative_bound_with_period_pair (sieve_error_term_def C P R t)

def denominator_bound_from_components_valuation_height_bounds_5_2 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), lfunction_is_hasse → local_root_bounds_and_continuity → hasse_bound_local →
    conductor_divides_level_valuation_height_bounds_5_3 → existence_small_period_lattice_point m → cusp_form_evaluation_bound → small_prime_not_dividing l →
    derivative_lfunction_bound C → weierstrass_period_lower_bound_valuation_height_bounds_5 P → lvalue_denominator_bound (explicit_bound_coefficient m l C P)

def point_reduction_from_derivative_bound : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), derivative_bound_with_period_pair S → height_lower_bound_c4_c6 → height_bound_exists_valuation_height_bounds_5 s →
    height_parallelogram_law → canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (d : ℝ)) → reduction_positive_definite_matrix →
    point_height_reduction (scaled_s_function S d)

def level_free_point_reduction_from_hypotheses : Prop :=
  ∀ d s : ℕ, height_bound_exists_valuation_height_bounds_5 s → height_parallelogram_law → canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (d : ℝ)) → reduction_positive_definite_matrix →
    point_height_reduction_no_level (power_factor d)

def main_counting_bound_statement_valuation_height_bounds_5 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), lfunction_is_hasse → local_root_bounds_and_continuity →
    hasse_bound_local → conductor_divides_level_valuation_height_bounds_5_3 → existence_small_period_lattice_point m → cusp_form_evaluation_bound → small_prime_not_dividing l →
    derivative_lfunction_bound C → weierstrass_period_lower_bound_valuation_height_bounds_5 P → height_bound_exists_valuation_height_bounds_5 s → torsion_subgroup_bounded t →
    linear_independent_height_bound_valuation_height_bounds_5 R → combined_derivative_and_denominator_bound (combined_bound_valuation_height_bounds_5_4 m l C P R t)

def modular_correspondence_conjunctive_bound : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), existence_of_period_pair_valuation_height_bounds_5_2 → lfunction_is_hasse → nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2 →
    conductor_divides_level_valuation_height_bounds_5_3 → conductor_divides_discriminant_bound_valuation_height_bounds_5_2 → l_function_denominator_bound_without_discriminant D → derivative_bound_with_period_pair S →
    exists_cusp_form_matching_Lfunction → lfunction_special_value_bound (scaled_discriminant_bound D) ∧
      derivative_bound_no_level (scaled_s_bound S)

def computability_package_for_k : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => k_combined_bound_fn K p.1 p.2.1 p.2.2) ∧
    Computable (k_explicit_bound K) ∧ Computable₂ (k_scaled_s_fn K) ∧
    Computable (k_height_function K) ∧ Computable (k_power_factor K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => k_combined_bound_full K p.1 p.2.1 p.2.2) ∧
    Computable (k_scaled_disc_bound K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => k_scaled_s_bound K p.1 p.2.1 p.2.2)

end valuation_height_bounds_4
