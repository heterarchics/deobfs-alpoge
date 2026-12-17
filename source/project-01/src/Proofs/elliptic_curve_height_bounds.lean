module
public import Proofs.elliptic_height_bounds
public import Proofs.height_bound_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds bounded_height_framework_2.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def elliptic_curve_height_bound_prop (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def elliptic_curve_x_bound_prop (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def auxiliary_threshold_m (m : ℕ) : ℕ := 151200 * m + 302399

def degree_bound_E (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (auxiliary_threshold_m m)

def coefficient_bound_C (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (auxiliary_threshold_m m) + d ^ 3 + d ^ 2)))

def specialized_degree_bound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := degree_bound_E (fun d n => 4 * E 5 d n) m

def specialized_coefficient_bound (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := coefficient_bound_C (C 5) m

def doubled_degree_bound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := specialized_degree_bound E (2 * m + 1)

def scaled_coefficient_bound_elliptic_curve_height_bound_conjecture (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * specialized_coefficient_bound C (2 * m + 1) ^ 2

end bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure
