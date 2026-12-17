module
public import Proofs.vojta_integral_functional
public import Proofs.resultant_ring_map
public import Proofs.step_infimum_distance_metric

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace lattice_component_shift
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem lattice_inf_shift {k : ℕ} (E : h.matrix_family_structure k) {x : L} (hp : E.bounded_prime_predicate (x, 1)) (j : ℕ) :
    E.atom_collection (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).preimage_2 (matrix_step_filtration_foundations.row_vector_from_pair (x, (1 : L)) (j + 1)) =
      (E.atom_collection j).map (matrix_step_filtration_foundations.bidiagonal_matrix (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have existence_of_differentiable_determinant_function := matrix_step_filtration_foundations.submodule_orthogonal_complement_eq_map (M := h.W.M) hp0 j
  have eval_linear_fiber_at_infinity : E.bounded_prime_predicate (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have directed_by_r := E.tomatrix_step_function_data_structure.distance_increment_step_pair (α := (1 : L)) (β := -x) (by simpa using eval_linear_fiber_at_infinity) j
  rw [existence_of_differentiable_determinant_function, ← directed_by_r]
  apply Subtype.ext
  change (E.atom_collection (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.atom_collection (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end lattice_component_shift
end additive_combinatorics_sieve.Field
