module
public import Proofs.elliptic_curve_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds bounded_height_framework_2.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def height_bound_conjecture_elliptic_curve_height_bound_conjecture (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (cyclic_triple_product t) ≤ non_unit_prime_height_sum (homogenizing_matrix t) +
          1 / ((n : ℝ) + 1) * log_height_one_sum (homogenizing_matrix t) + log |(discr F : ℝ)| + (C d n : ℝ)

def eisenstein_criterion_prop : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, uniform_filtration_lift_structure.height_bound_with_discriminant_height_bound_framework_5 E C → height_bound_conjecture_elliptic_curve_height_bound_conjecture (fun d n => 4 * E 5 d n) (C 5)

end bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure
