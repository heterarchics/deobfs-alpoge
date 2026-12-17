import Proofs.minimal_poly_approximation
import Proofs.specialization_height_data
import Proofs.lifted_pair_height_bound

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open entropy_decomposition_determinant MvPolynomial NumberField Height Module diophantine_approximation_height_bounds V V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

def bounded_element_existence_witt_vector_approximation_framework_3 : Prop := ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤
      C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def ideal_power_valuation_bounds : Prop := padic_local_global_approximation → finite_place_valuation_property → bounded_element_existence_witt_vector_approximation_framework_3

end bounded_height_framework.independent_pair_structure
