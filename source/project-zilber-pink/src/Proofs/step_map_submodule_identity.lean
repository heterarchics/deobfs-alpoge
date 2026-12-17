module
public import Proofs.submodule_step_truncation
public import Proofs.rank_extension_decomposition
public import Proofs.sub_map_shift_invariance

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
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem step_map_shifted_identity (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.antitone_word_structure E s W) {N : ℕ} (hN : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) e) (sub_infimum E s ((N : ℤ) - t) e) =
        (E.box_sum_over_finite_set (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (rank_extension_step_decomposition.step_equals_submodule_map E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have boolean_component_weight := sub_map_shift_invariance_2.sub_map_shift_invariance E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at boolean_component_weight
    rw [← boolean_component_weight, ih (by omega)]
    congr 1
    push_cast
    ring

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
