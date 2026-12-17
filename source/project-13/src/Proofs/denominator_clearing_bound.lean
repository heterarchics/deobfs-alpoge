import Proofs.schmidt_cscheme_reduction
import Proofs.minkowski_reduced_basis

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module height_bound_monomial_system

def height_offset (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F

def den_clearing_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ log_house m ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) + 2 * height_offset F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ log_house (y i) ≤ ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) + 2 * height_offset F

def scaled_integral_point_implication : Prop := number_field_ideal_element_bound → den_clearing_bound

end bounded_height_framework.algebraic_number_theory_minkowski
