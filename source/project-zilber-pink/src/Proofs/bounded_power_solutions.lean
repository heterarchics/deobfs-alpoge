import Proofs.schmidt_subspace_approximation_2
import Proofs.schwarz_lemma_hypothesis

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H
open MvPolynomial W
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)

def bounded_power_solution_prop : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  schmidt_subspace_conditions ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((Q + B + 2) ^ c) d ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def measure_block_decomposition_bound : Prop := ∀ e, ∃ c, complex_structure_data e c

end almost_complex_lattice_automorphic.smoothness_elimination_density.H
