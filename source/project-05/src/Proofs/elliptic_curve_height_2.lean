module
public import Proofs.abc_bounded_height_conjecture
public import Proofs.abc_conjecture_fermat
public import Proofs.binary_form_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Filter Topology WeierstrassCurve

def weierstrass_curve_from_int (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def elliptic_curve_discriminant (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def log_height_bound_valuation_height_bounds_5_3 (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev elliptic_curve_points_type (A B : ℤ) : Type := (weierstrass_curve_from_int A B).toAffine.Point

noncomputable def canonical_height_valuation_height_bounds_5_3 {A B : ℤ} (P : elliptic_curve_points_type A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def is_integer_point {A B : ℤ} : elliptic_curve_points_type A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P

def canonical_height_lower_bound_log_disc_valuation_height_bounds_5_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(elliptic_curve_discriminant A B : ℝ)| ≤ canonical_height_valuation_height_bounds_5_3 P

def uniform_bounded_torsion_valuation_height_bounds_5_3 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def uniform_bounded_torsion_finset_valuation_height_bounds_5_3 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ s : Finset (elliptic_curve_points_type A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def bounded_integer_points_in_subgroup : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ G : AddSubgroup (elliptic_curve_points_type A B), G.FG → ∀ s : Finset (elliptic_curve_points_type A B),
      (∀ P ∈ s, P ∈ G ∧ is_integer_point P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def implies_canonical_height_lower_bound_log_max : Prop := strong_abc_with_radical → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3

def implies_canonical_height_lower_bound_log_disc : Prop := strong_abc_with_radical → canonical_height_lower_bound_log_disc_valuation_height_bounds_5_3

def implies_uniform_bounded_torsion : Prop := strong_abc_with_radical → uniform_bounded_torsion_valuation_height_bounds_5_3

def implies_uniform_bounded_torsion_finset : Prop := strong_abc_with_radical → uniform_bounded_torsion_finset_valuation_height_bounds_5_3

def implies_bounded_integer_points : Prop := strong_abc_with_radical → elliptic_curve_height_bound_valuation_height_bounds_5_2 → bounded_integer_points_in_subgroup

def canonical_height_convergence : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canonical_height_valuation_height_bounds_5_3 P))

def height_quadratic_homogeneity : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ (P : elliptic_curve_points_type A B) (n : ℤ),
    canonical_height_valuation_height_bounds_5_3 (n • P) = (n : ℝ) ^ 2 * canonical_height_valuation_height_bounds_5_3 P

def height_parallelogram_law : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P Q : elliptic_curve_points_type A B,
    canonical_height_valuation_height_bounds_5_3 (P + Q) + canonical_height_valuation_height_bounds_5_3 (P - Q) = 2 * canonical_height_valuation_height_bounds_5_3 P + 2 * canonical_height_valuation_height_bounds_5_3 Q

def height_naive_approximation_bound : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B,
    |canonical_height_valuation_height_bounds_5_3 P - P.naiveHeight| ≤ C * log_height_bound_valuation_height_bounds_5_3 A B

def height_torsion_characterization : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B, canonical_height_valuation_height_bounds_5_3 P = 0 ↔ IsOfFinAddOrder P

def height_axioms_bundle : Prop :=
  canonical_height_convergence ∧ height_quadratic_homogeneity ∧ height_parallelogram_law ∧ height_torsion_characterization

def duplication_map {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def doubling_proportional_to_map : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • duplication_map A B P.xRep

def duplication_gcd_divisibility : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (duplication_map A B ![a, b] 0) (duplication_map A B ![a, b] 1) : ℤ) ∣ 4 * elliptic_curve_discriminant A B

def duplication_log_bound_valuation_height_bounds_5_2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖duplication_map A B v‖ - 4 * Real.log ‖v‖| ≤ C * log_height_bound_valuation_height_bounds_5_3 A B

noncomputable def iterated_duplication_polynomials (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => duplication_map A B (iterated_duplication_polynomials A B i)

noncomputable def height_basis_product (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, iterated_duplication_polynomials A B i 0 ^ (a i : ℕ) * iterated_duplication_polynomials A B i 1 ^ (3 - (a i : ℕ))

def height_polynomials_linearly_independent : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (height_basis_product A B j a))

noncomputable def evaluation_matrix_valuation_height_bounds_5 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (height_basis_product A B j a)

def evaluation_matrix_nonsingular : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (evaluation_matrix_valuation_height_bounds_5 A B j v).det ≠ 0

def linear_independence_implies_nonsingular : Prop := height_polynomials_linearly_independent → evaluation_matrix_nonsingular

def padic_val_nonneg_valuation_height_bounds_5 (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def integral_or_positive_val (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def bad_reduction_at_p {A B : ℤ} (p : ℕ) : elliptic_curve_points_type A B → Prop
  | .zero => False
  | .some x y _ => padic_val_nonneg_valuation_height_bounds_5 p x ∧ integral_or_positive_val p y ∧ integral_or_positive_val p (3 * x ^ 2 + A)

def determinant_divisibility_bound_valuation_height_bounds_5 : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ elliptic_curve_discriminant A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (evaluation_matrix_valuation_height_bounds_5 A B j v).det

def no_common_factor_at_bad_prime_valuation_height_bounds_5_2 : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : elliptic_curve_points_type A B,
    ¬ bad_reduction_at_p p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (duplication_map A B ![a, b] 0) (duplication_map A B ![a, b] 1) : ℤ)

def sum_log_primes_height_bound : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → elliptic_curve_points_type A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ elliptic_curve_discriminant A B ∧
          ∀ b (i : ℕ), ¬ bad_reduction_at_p p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, canonical_height_valuation_height_bounds_5_3 (P b) + C * 4 ^ j * j * log_height_bound_valuation_height_bounds_5_3 A B

def main_theorem_bundle_valuation_height_bounds_5 : Prop :=
  canonical_height_convergence → doubling_proportional_to_map → duplication_gcd_divisibility → duplication_log_bound_valuation_height_bounds_5_2 → evaluation_matrix_nonsingular →
    determinant_divisibility_bound_valuation_height_bounds_5 → no_common_factor_at_bad_prime_valuation_height_bounds_5_2 → sum_log_primes_height_bound

def bad_reduction_sum_nondegenerate : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : elliptic_curve_points_type A B,
    ¬ bad_reduction_at_p p P → ¬ bad_reduction_at_p p Q → ¬ bad_reduction_at_p p (P - Q)

def factorial_smoothing_not_bad : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ elliptic_curve_discriminant A B →
    ¬ (p : ℤ) ∣ A → ∀ P : elliptic_curve_points_type A B,
      ¬ bad_reduction_at_p p ((padicValInt p (elliptic_curve_discriminant A B) + 2).factorial • P)

def twelve_smoothing_not_bad : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ elliptic_curve_discriminant A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : elliptic_curve_points_type A B,
      ¬ bad_reduction_at_p p (12 • P)

def small_large_primes_of_discriminant (A B : ℤ) : Finset ℕ :=
  (elliptic_curve_discriminant A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (elliptic_curve_discriminant A B) ≤ 56

def log_primes_lower_bound_valuation_height_bounds_5 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    log_height_bound_valuation_height_bounds_5_3 A B / 20 - C ≤ ∑ p ∈ small_large_primes_of_discriminant A B, Real.log p

def log_primes_from_hypotheses : Prop := strong_abc_with_radical → log_primes_lower_bound_valuation_height_bounds_5

def height_lower_bound_non_torsion : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → J₀ ≤ log_height_bound_valuation_height_bounds_5_3 A B →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P

def auxiliary_conclusions_bundle : Prop :=
  height_quadratic_homogeneity → sum_log_primes_height_bound → bad_reduction_sum_nondegenerate → factorial_smoothing_not_bad → twelve_smoothing_not_bad →
    log_primes_lower_bound_valuation_height_bounds_5 → height_lower_bound_non_torsion

def final_step_to_main : Prop :=
  height_naive_approximation_bound → height_torsion_characterization → height_lower_bound_non_torsion → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3

def final_implication_valuation_height_bounds_5_2 : Prop := canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → canonical_height_lower_bound_log_disc_valuation_height_bounds_5_3

def bounded_add_order_of_finite_order_points : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ P : elliptic_curve_points_type A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def main_hypotheses_imply_bounded_order : Prop :=
  height_torsion_characterization → sum_log_primes_height_bound → bad_reduction_sum_nondegenerate → factorial_smoothing_not_bad → twelve_smoothing_not_bad →
    log_primes_lower_bound_valuation_height_bounds_5 → height_naive_approximation_bound → bounded_add_order_of_finite_order_points

def group_iso_under_scaling : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → elliptic_curve_discriminant A B ≠ 0 →
    Nonempty (elliptic_curve_points_type A B ≃+ elliptic_curve_points_type (u ^ 4 * A) (u ^ 6 * B))

def exists_minimal_form : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ no_high_power_divisibility A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def iso_and_minimal_imply_bounded_order : Prop :=
  group_iso_under_scaling → exists_minimal_form → bounded_add_order_of_finite_order_points → uniform_bounded_torsion_valuation_height_bounds_5_3

def descent_imply_target_valuation_height_bounds_5_2 : Prop :=
  doubling_proportional_to_map → uniform_bounded_torsion_valuation_height_bounds_5_3 → uniform_bounded_torsion_finset_valuation_height_bounds_5_3

def multiple_hypotheses_imply_final_valuation_height_bounds_5_2 : Prop :=
  elliptic_curve_height_bound_valuation_height_bounds_5_2 → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → height_naive_approximation_bound → height_parallelogram_law → height_quadratic_homogeneity →
    uniform_bounded_torsion_finset_valuation_height_bounds_5_3 → bounded_integer_points_in_subgroup

theorem hypotheses_imply_valuation_height_bounds_5 (hH : height_axioms_bundle) (hF : doubling_proportional_to_map) (hC : duplication_gcd_divisibility)
    (hA : duplication_log_bound_valuation_height_bounds_5_2) (hI : height_polynomials_linearly_independent) (local_cont_diff_congruence_2 : linear_independence_implies_nonsingular)
    (valuation_descend : determinant_divisibility_bound_valuation_height_bounds_5) (hN : no_common_factor_at_bad_prime_valuation_height_bounds_5_2) (h_proximity_bound : main_theorem_bundle_valuation_height_bounds_5) : sum_log_primes_height_bound :=
  h_proximity_bound hH.1 hF hC hA (local_cont_diff_congruence_2 hI) valuation_descend hN

theorem hypotheses_imply_canonical_height_lower_bound_log_max (hH : height_axioms_bundle) (approx_spec_factorization : height_naive_approximation_bound) (h_prime_sum_height : sum_log_primes_height_bound)
    (l_pos : bad_reduction_sum_nondegenerate) (complexification_tensor_lift : factorial_smoothing_not_bad) (hL2 : twelve_smoothing_not_bad)
    (hS : log_primes_from_hypotheses) (hE : auxiliary_conclusions_bundle) (h_k_exists : final_step_to_main) :
    implies_canonical_height_lower_bound_log_max :=
  fun h_bound_15 => h_k_exists approx_spec_factorization hH.2.2.2 (hE hH.2.1 h_prime_sum_height l_pos complexification_tensor_lift hL2 (hS h_bound_15))

theorem and_imply (hL : implies_canonical_height_lower_bound_log_max) (hD : final_implication_valuation_height_bounds_5_2) :
    implies_canonical_height_lower_bound_log_disc :=
  fun h_bound_15 => hD (hL h_bound_15)

theorem full_hypotheses_imply (hH : height_axioms_bundle) (approx_spec_factorization : height_naive_approximation_bound)
    (h_prime_sum_height : sum_log_primes_height_bound) (l_pos : bad_reduction_sum_nondegenerate) (complexification_tensor_lift : factorial_smoothing_not_bad)
    (hL2 : twelve_smoothing_not_bad) (hS : log_primes_from_hypotheses) (hT : main_hypotheses_imply_bounded_order)
    (h_left_kernel_3 : group_iso_under_scaling) (h_nonvanishing_frame : exists_minimal_form) (evaluate_at_infty : iso_and_minimal_imply_bounded_order) :
    implies_uniform_bounded_torsion :=
  fun h_bound_15 => evaluate_at_infty h_left_kernel_3 h_nonvanishing_frame (hT hH.2.2.2 h_prime_sum_height l_pos complexification_tensor_lift hL2 (hS h_bound_15) approx_spec_factorization)

theorem and_field_imply (hO : implies_uniform_bounded_torsion) (hF : doubling_proportional_to_map)
    (hC : descent_imply_target_valuation_height_bounds_5_2) : implies_uniform_bounded_torsion_finset :=
  fun h_bound_15 => hC hF (hO h_bound_15)

theorem final_implication_valuation_height_bounds_5_3 (hH : height_axioms_bundle) (approx_spec_factorization : height_naive_approximation_bound)
    (hL : implies_canonical_height_lower_bound_log_max) (hT : implies_uniform_bounded_torsion_finset) (hI : multiple_hypotheses_imply_final_valuation_height_bounds_5_2) :
    implies_bounded_integer_points :=
  fun h_bound_15 hHL => hI hHL (hL h_bound_15) approx_spec_factorization hH.2.2.1 hH.2.1 (hT h_bound_15)

end valuation_height_bounds_4
