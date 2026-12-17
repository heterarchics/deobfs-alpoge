module
public import Proofs.vojta_integral_functional
public import Proofs.submodule_step_truncation
public import Proofs.field_extension_coefficients
public import Proofs.step_function_transforms
public import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
namespace rank_extension_step_decomposition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

def extend_with_rank_data (E : h.matrix_family_structure k) (R : Fin k → ℕ) (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R v)) : matrix_step_filtration_foundations.matrix_step_function_data_structure h.W.M k where
  g := E.g
  det := E.det
  reduced_matrix_construction := E.reduced_matrix_construction
  z := E.z
  R := R
  int := hR

theorem extend_preserves_rank_extension_step_decomposition (E : h.matrix_family_structure k) (R : Fin k → ℕ) (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R v))
    (h₀ : E.bounded_prime_predicate (0, 1)) : (extend_with_rank_data E R hR).box_sum_over_finite_set (0, 1) = E.box_sum_over_finite_set (0, 1) := by
  have h₀' : (extend_with_rank_data E R hR).bounded_prime_predicate (0, 1) := h₀
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀', ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀]
  have key := matrix_step_filtration_foundations.shift_under_embedding E.tomatrix_step_function_data_structure (extend_with_rank_data E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [extend_with_rank_data]⟩) (fun v => by simp [extend_with_rank_data])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem extend_equals (E : h.matrix_family_structure k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (n * s v)) (e : ℕ) :
    (extend_with_rank_data E (fun v => n * s v) hR).atom_collection e = sub_infimum E s n e := by
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.atom_collection, sub_infimum, sub_step, extend_with_rank_data]
  push_cast
  rfl

theorem step_equals_submodule_map (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (n * s v)) (j : ℕ) :
    (E.box_sum_over_finite_set (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (j + 1)) (sub_infimum E s n (j + 1)) := by
  have h₀' : (extend_with_rank_data E (fun v => n * s v) hR).bounded_prime_predicate (0, 1) := h₀
  have key := matrix_submodule_construction.step_as_level_map (extend_with_rank_data E (fun v => n * s v) hR) h₀' j
  rw [extend_preserves_rank_extension_step_decomposition E _ hR h₀, extend_equals] at key
  have h_matrix_eq : ((extend_with_rank_data E (fun v => n * s v) hR).is_real_vector : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, extend_with_rank_data, Finset.mul_sum]
  rw [h_matrix_eq] at key
  exact key

end rank_extension_step_decomposition
end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
