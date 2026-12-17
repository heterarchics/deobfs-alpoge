import Proofs.modular_entropy_bounds
import Proofs.entropy_asymptotic_bounds
import Proofs.measure_divergence_invariance

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

abbrev integer_valued_function := saturation_set → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def measure_m_equals_opaque_constant (Z : σ → integer_valued_function) : Measure (σ → ℤ) := e7_structure.map fun ω α => Z α ω
def realizes_L (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ trace_sequence (measure_m_equals_opaque_constant Z) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α)) ≤ π
def has_bound_predicate (X : integer_valued_function) (x π : ℝ) : Prop := Loc X ∧ trace_sequence (e7_structure.map X) (uniform_measure_on_symmetric_interval x) ≤ π
def bounded_prime_predicate (Z Z' : σ → integer_valued_function) (π : ℝ) : Prop := probability_x (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def approximation_data_structure_inner_product_convergence (Z : σ → integer_valued_function) (Q : σ → ℕ) (π : ℝ) : Prop :=
  trace_sequence (e7_structure.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => uniform_on_integer_interval (Q α : ℤ)) ≤ π
def transformed_process (g : exists_renaming_subgroup) (Z : σ → integer_valued_function) : σ → integer_valued_function := fun α => loc_action g (Z α)
def unit_from_truncation [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) (β χ : ℤ) : σ → integer_valued_function :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def entropy_decomposition_matrix_word_quotient_entropy_3 (V : τ → integer_valued_function) (w : τ → ℝ) (I' : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set pair_index_type_entropy_decomposition_determinant)) ∧ measure_m_equals_opaque_constant V = Measure.pi fun β => uniform_measure_on_symmetric_interval (w β)
def exp_ratio_expression (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def good_polynomial_condition_approximation_framework [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E : σ → saturation_set → ZMod q) (p : ℝ) : Prop :=
  proper_analytic_action_data (fun ω α => E α ω) ∧ probability_x (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end bounded_height_framework.E
