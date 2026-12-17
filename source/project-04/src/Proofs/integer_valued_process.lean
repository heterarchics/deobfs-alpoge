import Proofs.entropy_modular_bounds
import Proofs.entropy_data_processing
import Proofs.measure_total_variation

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

abbrev integer_valued_function := product_finite_type → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def C_measure_equals (Z : σ → integer_valued_function) : Measure (σ → ℤ) := valuation_adic_condition.map fun ω α => Z α ω
def transcendence_basis_structure (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ instance_transfer (C_measure_equals Z) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) ≤ π
def field_extension_data (X : integer_valued_function) (x π : ℝ) : Prop := Loc X ∧ instance_transfer (valuation_adic_condition.map X) (eventually_height_and_prime_bounds_3 x) ≤ π
def exists_nonvanishing_homogeneous (Z Z' : σ → integer_valued_function) (π : ℝ) : Prop := probability_x (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def approximation_data_structure_inner_product_convergence (Z : σ → integer_valued_function) (Q : σ → ℕ) (π : ℝ) : Prop :=
  instance_transfer (valuation_adic_condition.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => uniform_on_integer_interval (Q α : ℤ)) ≤ π
def transformed_process (g : exists_renaming_subgroup) (Z : σ → integer_valued_function) : σ → integer_valued_function := fun α => loc_rename g (Z α)
def elementary_row_equiv [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) (β χ : ℤ) : σ → integer_valued_function :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def entropy_decomposition_matrix_word_quotient_entropy_2 (V : τ → integer_valued_function) (w : τ → ℝ) (I' : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set pair_index_type_entropy_decomposition_determinant)) ∧ C_measure_equals V = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β)
def exp_ratio_expression (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def good_polynomial_condition_approximation_framework [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ) : Prop :=
  uniform_random_variable (fun ω α => E α ω) ∧ probability_x (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end bounded_height_framework.E
