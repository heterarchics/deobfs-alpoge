module
public import Proofs.bounded_height_definitions
public import Proofs.pythagorean_points_conjecture

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

section Metric

variable {α : Type} [PseudoMetricSpace α]

def injective_points_in_set_with_pairwise_property {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, dist_is_bounded_rational g (p i) (p j)

def all_points_satisfy_pairwise_property {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, dist_is_bounded_rational b z (p i)

def crossing_property_algebraic_height_bounds_2 (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), injective_points_in_set_with_pairwise_property g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → all_points_satisfy_pairwise_property g (Set.range w) u → all_points_satisfy_pairwise_property b (S ∩ Γ) u

end Metric

def is_line_or_circle (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = line_set_valuation_log_height_conjectures a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def noncollinear_g_config (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  rational_distance_set S ∧ injective_points_in_set_with_pairwise_property g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def bounded_function_crossing_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), rational_distance_set S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → crossing_property_algebraic_height_bounds_2 2 g (B g) S (line_set_valuation_log_height_conjectures a b c)

def sphere_covering_property (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), rational_distance_set S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      crossing_property_algebraic_height_bounds_2 3 g (B g) S (Metric.sphere c r)

def grid_line_covering_with_exception (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    noncollinear_g_config g S p → all_points_satisfy_pairwise_property (B g) S p ∨ ∃ Γ, is_line_or_circle Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ all_points_satisfy_pairwise_property (B g) (S \ Γ) p

def grid_covering_finite_exception (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    noncollinear_g_config g S p → (∃ Γ, is_line_or_circle Γ ∧ (S \ Γ).encard ≤ 4) ∨ all_points_satisfy_pairwise_property (B g) S p

def grid_covering_with_restricted_property (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    noncollinear_g_config g S p →
      (∃ Γ, is_line_or_circle Γ ∧ (S \ Γ).encard ≤ 4 ∧ all_points_satisfy_pairwise_property (B g) (S \ Γ) p) ∨
        all_points_satisfy_pairwise_property (B g) S p

def grid_covering_or_cardinality_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    noncollinear_g_config g S p → (∃ Γ, is_line_or_circle Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def vanishing_polynomial_degree_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    noncollinear_g_config g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def dense_complement_property (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    noncollinear_g_config g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def rational_distance_bounded_algebraic_dependence (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, prop_rational_bounded_by_g g (P i).1 ∧ prop_rational_bounded_by_g g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → bounded_algebraic_dependence (B g) ![x, y]

def real_distance_rational_property_four_points (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → noncollinear_triple P →
    (∀ i, prop_rational_bounded_by_g g (P i).1 ∧ prop_rational_bounded_by_g g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        bounded_algebraic_dependence (B g) ![x, y]

def unit_square_rational_distance_property (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → bounded_algebraic_dependence b ![x, y]

def iterated_bound_from_four_arg_function (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate_power (four_arg_sum_bound A) 12

end valuation_height_bounds_4.algebraic_height_bounds
