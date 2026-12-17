module
public import Proofs.hensel_lift_height_bound
public import Proofs.algebraic_height_bounds_3
public import Proofs.poly_growth_bounds
public import Proofs.iterated_power_growth_bound

@[expose] public section

open scoped BigOperators
noncomputable section

def diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 : Prop := ∀ d n : ℕ,
  height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (is_scalar_tower_map 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace bounded_height_framework_2.One
open MvPolynomial NumberField bounded_height_framework_2.height_bound_implications.Core bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

def witt_vector_coefficient_evaluation {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def taylor_trailing_degree : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b s r a), 2 ≤ X → r ≤ b →
  ∃ S' : galois_descent_data_galois_descent_heights X ((b + 2) ^ 3) s r a, S'.coord_change_map = S.coord_change_map ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.coord_change_map).toRingHom (witt_vector_coefficient_evaluation S' i) ≠ 0

def hensel_lift_power_series_hensel_lift_main_2 : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 → (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def resultant_degree_bounds_3 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (G i)) → choice_admissibility X b P →
    ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X ((b + 2) ^ 16 ^ (r + 1)) R ∧
      ∀ (A : Type) [CommRing A] (t : Fin s → A) (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
        R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def height_bound_evaluation : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (P : MvPolynomial (Fin d) ℤ),
  Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e → mv_polynomial_coefficient_sum_abs P ≤ X ^ b →
    Height.logHeight₁ (aeval (charpoly_coeff_vector d x₀) P) ≤ e * d ^ 2 * (diophantine_approximation_height_bounds.ht x₀ + 1) + b * Real.log X

def submatrix_height_monotonicity_hensel_lift_main_2_2 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ) (V : Matrix σ ι' ℚ) (G G' : ℝ),
  G' ≤ G → green_function_bound (x ∘ f) (V.submatrix id f) G → green_function_bound x V G'

def right_component_with_correction {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r → ℚ) (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def reduced_local_data_structure {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r → ℚ) : Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.coord_change_map).toRingHom (witt_vector_coefficient_evaluation S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.coord_change_map).toRingHom (witt_vector_coefficient_evaluation S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.coord_change_map (pderiv c P) * witt_vector_coefficient_evaluation S i ^ k) = 0

def alternative_height_or_vanishing : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → reduced_local_data_structure S w → (∀ i, choice_admissibility 2 c (ξ i)) →
    height_bound_exists_diophantine_approximation_framework_2 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.coord_change_map ∨ liftability_condition ξ a (Matrix.of (right_component_with_correction S w))

def auxiliary_system_construction : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → reduced_local_data_structure S w → (∀ i, choice_admissibility 2 c (ξ i)) →
  (∀ i, S.coord_change_map i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ) (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'), 0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, choice_admissibility X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧ aeval x (bounded_height_framework_2.V.four_distinct_indices.det_ratio_def ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    busemann_retraction_structure ρ x V ∧ (∀ i, x (.inl i) = S.coord_change_map i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * right_component_with_correction S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ mv_polynomial_coefficient_sum_abs P ≤ X ^ (c + 3 * b + 1) ∧ x l = aeval a P

def tower_level_computation (d n L : ℕ) : ℕ := threshold_parameter (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def matrix_reduction_relation : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : galois_descent_data_galois_descent_heights X (2 ^ 2 ^ L) s r (charpoly_coeff_vector d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r = d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → diophantine_approximation_height_bounds.ht x₀ / (n + 2) ≤ diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ tower_level_computation d n L : ℕ) * Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ →
  root_coefficient_relations (2 ^ 2 ^ tower_level_computation d n L) m (diophantine_approximation_height_bounds.ht x₀) S.coord_change_map

def power_series_coeff_one : Prop := hensel_lift_power_series_hensel_lift_main_2 → resultant_degree_bounds_3 → alternative_height_or_vanishing
def main_log_height_bound_2 : Prop := taylor_trailing_degree → alternative_height_or_vanishing → auxiliary_system_construction → height_bound_evaluation → submatrix_height_monotonicity_hensel_lift_main_2_2 → schanuel_height_assembly → main_statement_specialized → matrix_reduction_relation

def auxiliary_bound_gaussian_theta_transformations (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => b_times_b_plus_six_plus_one (2 ^ 2 ^ L)
  | s + 1, L => (4 * auxiliary_bound_gaussian_theta_transformations d n s (tower_level_computation d n L + 6) + 2) ^ 2 ^ 2 ^ tower_level_computation d n L

def main_property_holds_unconditionally (d n : ℕ) : ℕ := auxiliary_bound_gaussian_theta_transformations d n d (d + n + 2)

def linear_independence_from_norm_bound_implies_main_conjecture : Prop := step_down_property dual_extension_main_theorem.large_bound_expr → height_bound_property_algebraic_height_bounds_5_2 b_times_b_plus_six_plus_one → monotonicity_property_algebraic_height_bounds_5 → matrix_reduction_relation →
  ∀ d n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (main_property_holds_unconditionally d n)

def factorial_growth_bound_hensel_lift_main_2 : Prop := ∀ d n : ℕ,
  main_property_holds_unconditionally d n ≤ diophantine_approximation_height_bounds.is_scalar_tower_map 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end bounded_height_framework_2.One
