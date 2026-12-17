module

public import Proofs.measure_cell_lattice
import Proofs.cell_lp_function
import Proofs.step_cell_limits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
theorem pairwise_orthogonality.exists_step_function_coupling {J : Type} [Countable J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ C : measure_cell_structure (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, is_orthogonal_at_level (x j) (x' j) S) → C.is_orthogonal_at_level S :=
  boolean_lattice_measure_representation.exists_step_function_coupling h
theorem pairwise_orthogonality.isometric_Lp_embedding {J : Type} [Fintype J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (tag_of : Lp ℝ 2 ν → step_function_structure_entropy_decomposition_determinant L), Isometry tag_of ∧
      (∀ f g, tag_of (f + g) = tag_of f ⊞₂ tag_of g) ∧ (∀ (c : ℝ≥0) f, tag_of ((c : ℝ) • f) = c • tag_of f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ tag_of f = x j ∧ tag_of (-f) = x' j) ∧
      (∀ f, (tag_of f).pushforward_measure = ν.map f) ∧
      ∀ S, (∀ j, is_orthogonal_at_level (x j) (x' j) S) → ∀ f, is_orthogonal_at_level (tag_of f) (tag_of (-f)) S := by
  obtain ⟨C, hc, hk⟩ := boolean_lattice_measure_representation.exists_step_function_coupling h
  refine ⟨C.ν, inferInstance, C.tag_of, C.lp_to_step_isometry, C.lp_to_step_additive, fun c f => C.embedding_preserves_scalar_mult c f,
    fun j => measurable_filtration_measure.exists_lp_function_matching_cell_decomposition C (measurable_pi_apply j) (hc j), C.marginal_eq_pushforward,
    fun S hS f => (C.equality_characterization S).1 (hk S hS) f⟩
theorem swap_product_zmod_approx {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L} (C : measure_cell_structure (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.tag_of f = x j ∧ C.tag_of (-f) = x' j :=
  measurable_filtration_measure.exists_lp_function_matching_cell_decomposition C (measurable_pi_apply j) (h j)
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
