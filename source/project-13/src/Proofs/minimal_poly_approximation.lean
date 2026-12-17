import Proofs.witt_vector_height_bounds_2
import Proofs.poly_eval_variable_split
import Proofs.witt_vector_valuation_filtration
import Proofs.height_bound_generator_system
import Proofs.squarefree_root_height_bound

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds V
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

structure filtration_data_structure_submodule_filtration_floor_decomposition (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  unit_ratio_nonvanishing : IntermediateField.adjoin E {θ} = ⊤
  variable_inclusion_map_substitution_polynomial_construction : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : filtration_data_structure_submodule_filtration_floor_decomposition E F d z)
def action_2 (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def derivative_of_minimal_polynomial : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def power_param (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.action_2 β N) * Algebra.norm E κ.derivative_of_minimal_polynomial ^ M)⁻¹
end filtration_data_structure_submodule_filtration_floor_decomposition

def padic_local_global_approximation : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)

end bounded_height_framework.independent_pair_structure
