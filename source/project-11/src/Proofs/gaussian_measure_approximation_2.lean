import Proofs.entropy_modular_bounds
import Proofs.entropy_data_processing
import Proofs.measure_total_variation
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

abbrev integer_field_index := product_finite_type → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def gaussian_measure_on_integer_field (Z : σ → integer_field_index) : Measure (σ → ℤ) := well_typed_assignment.map fun ω α => Z α ω

def gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (Z : σ → integer_field_index) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ total_variation_distance (gaussian_measure_on_integer_field Z) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) ≤ π

def locally_approximable_within_error (X : integer_field_index) (x π : ℝ) : Prop := Loc X ∧ total_variation_distance (well_typed_assignment.map X) (eventually_height_and_prime_bounds_3 x) ≤ π

def disagreement_probability_le (Z Z' : σ → integer_field_index) (π : ℝ) : Prop :=
  probability_x (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def modular_reduction_error_le (Z : σ → integer_field_index) (Q : σ → ℕ) (π : ℝ) : Prop :=
  total_variation_distance (well_typed_assignment.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => uniform_on_integer_interval (Q α : ℤ)) ≤ π

def apply_function_to_family (g : exists_renaming_subgroup) (Z : σ → integer_field_index) : σ → integer_field_index := fun α => loc_rename g (Z α)

def linear_combination_update_multivariate_polynomial_homogeneous [DecidableEq σ] (Z : σ → integer_field_index) (α γ : σ) (β χ : ℤ) : σ → integer_field_index :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def dependent_family_with_product_measure (V : τ → integer_field_index) (w : τ → ℝ) (I' : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set pair_index_type_entropy_decomposition_determinant)) ∧ gaussian_measure_on_integer_field V = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)

def approximation_by_modular_encoding [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p : ℝ) :
    Prop :=
  uniform_random_variable (fun ω α => E α ω) ∧ probability_x (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end multivariate_polynomial_homogeneous
