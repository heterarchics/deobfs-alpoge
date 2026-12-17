import Proofs.witt_vector_reduction
import Proofs.minkowski_reduced_basis

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module height_bound_monomial_system

def height_bound_constant_def (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F

def height_discriminant_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι) (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ log_house m ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) + 2 * height_bound_constant_def F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ log_house (y i) ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) + 2 * height_bound_constant_def F

def scaled_integral_point_implication : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → height_discriminant_bounds

end bounded_height_framework.algebraic_number_theory_minkowski
