module

public import Proofs.measure_cell_lattice
import Proofs.measurable_cell_lp2
import Proofs.step_lattice_infimum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
theorem pairwise_orthogonality.pairing_extension {J : Type} [Countable J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ C : measure_cell_structure (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, is_orthogonal_at_level (x j) (x' j) S) → C.is_orthogonal_at_level S := boolean_lattice_measure_representation.pairing_extension h
theorem pairwise_orthogonality.sorted_enumeration_exists {J : Type} [Fintype J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (tag_of : Lp ℝ 2 ν → step_function_structure_entropy_decomposition_determinant L), Isometry tag_of ∧
      (∀ f g, tag_of (f + g) = tag_of f ⊞₂ tag_of g) ∧ (∀ (c : ℝ≥0) f, tag_of ((c : ℝ) • f) = c • tag_of f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ tag_of f = x j ∧ tag_of (-f) = x' j) ∧
      (∀ f, (tag_of f).C_measure_equals = ν.map f) ∧
      ∀ S, (∀ j, is_orthogonal_at_level (x j) (x' j) S) → ∀ f, is_orthogonal_at_level (tag_of f) (tag_of (-f)) S := by
  obtain ⟨C, coord, step_bound_transfer⟩ := h.pairing_extension
  exact ⟨C.ν, C.fin, C.tag_of, C.to_stepFunction_isometry, C.to_stepFunction_add, C.to_stepFunction_smul,
    fun j => measurable_filtration_measure.exists_Lp2_function_matching_cells C (measurable_pi_apply j) (coord j), C.to_stepFunction_marginal_measure,
    fun S hS => (C.stab_iff_stabilizes_all_pi S).1 (step_bound_transfer S hS)⟩
theorem nonzero_fibonacci_coefficient {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L} (C : measure_cell_structure (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.tag_of f = x j ∧ C.tag_of (-f) = x' j :=
  measurable_filtration_measure.exists_Lp2_function_matching_cells C (measurable_pi_apply j) (h j)
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
