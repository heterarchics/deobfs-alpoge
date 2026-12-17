module
public import Proofs.height_bound_conjecture
public import Proofs.elliptic_curve_height
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds bounded_height_framework_2.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def conditional_bound_on_transformed_sequences : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, height_bound_conjecture_elliptic_curve_height_bound_conjecture E C → weighted_homogeneous_descent_elliptic_curve_height_bounds_4 → elliptic_curve_field_existence → discriminant_height_inequality_elliptic_curve_height_bound_conjecture →
    uniform_height_bound_elliptic_curve_height_bound_conjecture 50400 → number_field_height_inequality_elliptic_curve_height_bound_conjecture 9 → elliptic_curve_height_bound_prop (degree_bound_E E) (coefficient_bound_C C)

def odd_index_subsequence_property : Prop :=
  ∀ E C : ℕ → ℕ, elliptic_curve_height_bound_prop E C →
    elliptic_curve_x_bound_prop (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def implies_opaque_property_def : Prop := ∀ E C : ℕ → ℕ, elliptic_curve_height_bound_prop E C → elliptic_discriminant_bound

def implies_opaque_property_2_def : Prop := ∀ E C : ℕ → ℕ, elliptic_curve_x_bound_prop E C → elliptic_x_coordinate_bound

def computability_preservation_elliptic_curve_height_bound_conjecture : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (specialized_degree_bound E) ∧ Computable (specialized_coefficient_bound C) ∧
        Computable (doubled_degree_bound E) ∧ Computable (scaled_coefficient_bound_elliptic_curve_height_bound_conjecture C)

end bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure
