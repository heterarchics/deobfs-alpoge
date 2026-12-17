module
public import Proofs.rational_distance_vojta

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

def binomial_bounds_conjunction {F : Type} [Field F] [NumberField F] (p q : Finset F) (z w : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def congruence_symmetry (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p q : Finset F, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 2) F) (C : ℝ), G ≠ 0 ∧
    ∀ z w : F, z ∉ p → w ∉ q → MvPolynomial.eval ![z, w] G ≠ 0 →
      ((p.card : ℝ) - 1 - ε) * ht z + ((q.card : ℝ) - 1 - ε) * ht w ≤
        binomial_bounds_conjunction p q z w + C

def quadratic_field_approximation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → congruence_symmetry F

def rational_pythagorean_points_conjecture : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ x y : ℚ, (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) →
      MvPolynomial.eval ![x, y] Q = 0

def noncollinear_triple (P : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ i j k : Fin 4, ((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0

def real_pythagorean_points_conjecture : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → noncollinear_triple P →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        MvPolynomial.eval ![x, y] Q = 0

def unit_square_pythagorean_conjecture : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
    (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
        (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → MvPolynomial.eval ![x, y] Q = 0

def line_set_valuation_log_height_conjectures (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def line_intersection_complement_bound : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ line_set_valuation_log_height_conjectures a b c).Infinite → (S \ line_set_valuation_log_height_conjectures a b c).encard ≤ 4

def sphere_intersection_complement_bound : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r → (S ∩ Metric.sphere c r).Infinite →
      (S \ Metric.sphere c r).encard ≤ 4

def infinite_set_contains_line_or_sphere : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ line_set_valuation_log_height_conjectures a b c).Infinite) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def complement_of_line_or_sphere_bounded : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S \ line_set_valuation_log_height_conjectures a b c).encard ≤ 4) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S \ Metric.sphere c r).encard ≤ 4

def quadratic_approx_implies_rational_pythagorean : Prop := quadratic_field_approximation → rational_pythagorean_points_conjecture

def quadratic_approx_implies_real_pythagorean : Prop := quadratic_field_approximation → real_pythagorean_points_conjecture

def quadratic_approx_implies_unit_square_pythagorean : Prop := quadratic_field_approximation → unit_square_pythagorean_conjecture

def implication_to_line_bound : Prop := three_ideal_height_bound → line_intersection_complement_bound

def implication_to_sphere_bound : Prop := three_ideal_height_bound → sphere_intersection_complement_bound

def implication_line_or_sphere_to_complement_bound : Prop := infinite_set_contains_line_or_sphere → three_ideal_height_bound → complement_of_line_or_sphere_bounded

end valuation_height_bounds_4.valuation_log_height_conjectures
