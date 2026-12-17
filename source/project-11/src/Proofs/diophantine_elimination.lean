import Proofs.padic_derivative_nondegeneracy
import Proofs.hensel_lift_transcendence_3

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial Height _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

def nonvanishing_condition_variable_elimination_step_group {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := bounded_by_V (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => edge_point y (v a) (ξ i) / aeval y (ξ i)) V

def diophantine_approximation_property_def (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X E t

def collision_with_bounded_evaluation {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (coloring_exists : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ coloring_exists v = coloring_exists v' ∧ ∀ i, padic_derivative_bound M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |edge_point y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |edge_point y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def iterated_derivative_bounds_2 : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → jacobian_nondegeneracy_algebraic_independence_bounding T ρ y → H ≠ 0 → H.vars ⊆ T →
      number_field_height_closure.size_constraints X b H →
  aeval y H = 0 → number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, number_field_height_closure.size_constraints X ((b + 1) ^ 2) R ∧ jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j) (Function.update ρ j R) y

def extension_with_linear_independence : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, number_field_height_closure.size_constraints X b (ρ i)) →
  jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y → (∀ i, main_estimates_and_descent c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, number_field_height_closure.size_constraints X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          witt_vector_height_assembly.hensel_lift_transcendence.busemann_retraction_structure ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = edge_point y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, main_estimates_and_descent (c + 2) P ∧ x l = aeval y P

def matrix_nonvanishing_implication_def : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ bounded_by_V f (fun i a => V a i / f i) W) →
      witt_vector_height_assembly.hensel_lift_transcendence.auxiliary_bound_property_hensel_lift_transcendence f V (W - s ^ 2)

def rational_height_bounds_2 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), main_estimates_and_descent c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def auxiliary_degree_parameter_def (A L : ℕ) : ℕ := witt_vector_height_assembly.hensel_lift_transcendence.threshold_parameter (2 ^ (4 * A + 4)) 1 (L + 2)

def main_dichotomy_def : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, number_field_height_closure.size_constraints X (2 ^ 2 ^ L) (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y →
      (∀ i, main_estimates_and_descent (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ auxiliary_degree_parameter_def A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ nonvanishing_condition_variable_elimination_step_group ξ y v (2 * J)) ∨
        number_field_height_closure.small_height_root_exists (2 ^ 2 ^ auxiliary_degree_parameter_def A L) m J (y ∘ e)

def complexity_parameter_variable_elimination_step_group (A : ℕ) : ℕ := sub_fin_succ 3 (100 * (A + 1) ^ 2)

def dichotomy_with_embedding : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, main_estimates_and_descent (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ complexity_parameter_variable_elimination_step_group A : ℕ) ≤ J →
    diophantine_approximation_property_def m (complexity_parameter_variable_elimination_step_group A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ nonvanishing_condition_variable_elimination_step_group ξ y v (2 * J)

def dichotomy_with_collision : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (coloring_exists : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, main_estimates_and_descent (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ complexity_parameter_variable_elimination_step_group (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        diophantine_approximation_property_def m (complexity_parameter_variable_elimination_step_group (3 * A + 2)) J (y ∘ t) ∨ collision_with_bounded_evaluation ξ y M ((A + 1) * ρ) coloring_exists

def existence_of_bad_tuple : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ diophantine_approximation_property_def (4 * a * (E + 2) ^ (k + 1)) E J t

def padic_norm_log_properties : Prop := seminorm_approximation_pairings.finite_places_bijection.finite_places_bijection_primes → matrix_nonvanishing_implication_def
def implies_main_dichotomy : Prop := extension_with_linear_independence → matrix_nonvanishing_implication_def → witt_vector_height_assembly.hensel_lift_transcendence.submatrix_preservation_hensel_lift_transcendence_2 → rational_height_bounds_2
    → witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2 → main_dichotomy_def
def iterated_sequence_growth : Prop := iterated_derivative_bounds_2 → main_dichotomy_def → dichotomy_with_embedding
def chain_indicator_evaluation : Prop := polynomial_l1_norm_height → collision_existence → dichotomy_with_embedding → dichotomy_with_collision

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
