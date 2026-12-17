import Proofs.hensel_lift_height_bound
import Proofs.iterated_power_growth_bound
import Proofs.weighted_sum_abs_bounds
import Proofs.number_field_height_closure

section

open scoped BigOperators
noncomputable section

def diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 : Prop := ∀ d n : ℕ,
  height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (sub_fin_succ 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open MvPolynomial NumberField

def scaled_left_sum {X b s r d : ℕ} {a : Fin d → ℚ} (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def taylor_trailing_degree : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : number_field_height_closure.galois_descent_data_galois_descent_heights X ((b + 2) ^ 3) s r a, S'.restrict_evaluation_to_finset = S.restrict_evaluation_to_finset ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.restrict_evaluation_to_finset).toRingHom (scaled_left_sum S' i) ≠ 0

def hensel_lift_power_series_hensel_lift_transcendence : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def resultant_degree_bounds_4 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ number_field_height_closure.poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (G i)) →
    number_field_height_closure.size_constraints X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      number_field_height_closure.poly_of_mv_poly_bounded_algebraic_height_bounds_5 X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def height_bounds_number_field : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ X ^ b → Height.logHeight₁ (aeval (number_field_height_closure.charpoly_coefficient_map d x₀) P) ≤
        e * d ^ 2 * (diophantine_approximation_height_bounds.ht x₀ + 1) + b * Real.log X

def submatrix_preservation_hensel_lift_transcendence_2 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → auxiliary_bound_property_hensel_lift_transcendence (x ∘ f) (V.submatrix id f) G →
      auxiliary_bound_property_hensel_lift_transcendence x V G'

def right_coefficient_correction {X b s r d : ℕ} {a : Fin d → ℚ} (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def partial_derivative_expansion {X b s r d : ℕ} {a : Fin d → ℚ} (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.restrict_evaluation_to_finset).toRingHom (scaled_left_sum S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.restrict_evaluation_to_finset).toRingHom (scaled_left_sum S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.restrict_evaluation_to_finset (pderiv c P) * scaled_left_sum S i ^ k) = 0

def dichotomy_solution_or_nonvanishing : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → partial_derivative_expansion S w →
    (∀ i, number_field_height_closure.size_constraints 2 c (ξ i)) → number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.restrict_evaluation_to_finset ∨
        power_series_lifting_property ξ a (Matrix.of (right_coefficient_correction S w))

def extended_system_construction_hensel_lift_transcendence : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → partial_derivative_expansion S w →
      (∀ i, number_field_height_closure.size_constraints 2 c (ξ i)) →
  (∀ i, S.restrict_evaluation_to_finset i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, number_field_height_closure.size_constraints X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    busemann_retraction_structure ρ x V ∧ (∀ i, x (.inl i) = S.restrict_evaluation_to_finset i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * right_coefficient_correction S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def tower_level_computation (d n L : ℕ) : ℕ := threshold_parameter (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def field_lifting_and_implicit_function : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : number_field_height_closure.galois_descent_data_galois_descent_heights X (2 ^ 2 ^ L) s r (number_field_height_closure.charpoly_coefficient_map d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → diophantine_approximation_height_bounds.ht x₀ / (n + 2) ≤
      diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ tower_level_computation d n L : ℕ) * Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ →
  number_field_height_closure.small_height_root_exists (2 ^ 2 ^ tower_level_computation d n L) m (diophantine_approximation_height_bounds.ht x₀) S.restrict_evaluation_to_finset

def power_series_coeff_one : Prop := hensel_lift_power_series_hensel_lift_transcendence → resultant_degree_bounds_4 → dichotomy_solution_or_nonvanishing
def main_log_height_bound : Prop := taylor_trailing_degree → dichotomy_solution_or_nonvanishing → extended_system_construction_hensel_lift_transcendence → height_bounds_number_field → submatrix_preservation_hensel_lift_transcendence_2 → schanuel_height_assembly →
    main_theorem_statement_hensel_lift_main_2 → field_lifting_and_implicit_function

def tower_sequence_hensel_lift_transcendence (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => number_field_height_closure.b_times_b_plus_six_plus_one (2 ^ 2 ^ L)
  | s + 1, L => (4 * tower_sequence_hensel_lift_transcendence d n s (tower_level_computation d n L + 6) + 2) ^ 2 ^ 2 ^ tower_level_computation d n L

def tower_growth_bound_holds (d n : ℕ) : ℕ := tower_sequence_hensel_lift_transcendence d n d (d + n + 2)

def iterated_growth_contradiction : Prop := number_field_height_closure.step_down_property number_field_height_closure.step_down_property.large_bound_expr →
    number_field_height_closure.height_bound_trivial_case number_field_height_closure.b_times_b_plus_six_plus_one →
  number_field_height_closure.monotonicity_in_parameters_number_field_height_closure → field_lifting_and_implicit_function → ∀ d n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (tower_growth_bound_holds d n)

def factorial_growth_bound_hensel_lift_main_2 : Prop := ∀ d n : ℕ,
  tower_growth_bound_holds d n ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
