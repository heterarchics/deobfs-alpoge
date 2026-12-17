import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace lattice_map_transform_properties

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_sub_top_eq_pow : A.B.map_stab ℓ (⊤ : A.M.Sub ι) = (A.prime_subgroup ℓ).T.o.pow ι :=
  shifted_submodule_shift.eq_of_le_same_volume (A.B.approx_dual_basis ℓ ⊤).1 shifted_submodule_shift.top_submodule_is_full_rank (A.B.approx_dual_basis ℓ ⊤).1.2.1 (by
    rw [(A.B.approx_dual_basis ℓ ⊤).2, shifted_submodule_shift.top_submodule_card_eq_fintype_card, finite_strict_complete_distance.val_top_formula, A.top_val, mul_one])

theorem lattice_map_bot_is_bot : A.B.map_stab ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (shifted_submodule_shift.eq_of_le_same_volume shifted_submodule_shift.bot_is_linear_with_zero (A.B.approx_dual_basis ℓ ⊥).1 bot_le
    (by rw [(A.B.approx_dual_basis ℓ ⊥).2, shifted_submodule_shift.bottom_submodule_card_is_zero, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation])).symm

theorem lattice_map_inf_commutativity (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.map_stab ℓ (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.map_stab ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ := by
  rw [A.B.index_map_matrix, lattice_map_bot_is_bot]

omit [Fintype ι] [Fintype κ] in
theorem ring_hom_map_matrix_id (t : Matrix κ ι ℤ) : matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_map_int_to_ring (𝓞 A.F) t) = matrix_map_int_to_ring A.F t := by
  ext k i
  simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring]

theorem lattice_map_le_map_of_transformed (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.map_stab ℓ S).map t ≤ A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) :=
  calc (A.B.map_stab ℓ S).map t = A.B.op ℓ (matrix_map_int_to_ring (𝓞 A.F) t) (A.B.map_stab ℓ S) := (A.B.op_matrix_map_eq ℓ t _).symm
    _ ≤ A.B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_map_int_to_ring (𝓞 A.F) t))) := A.B.tate_data ℓ _ S
    _ = A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) := by rw [ring_hom_map_matrix_id]

end lattice_map_transform_properties

theorem bilinear_form_top_bottom_condition_holds : lattice_map_transform_properties := fun A ℓ _ _ _ _ t S =>
  ⟨lattice_map_transform_properties.matrix_sub_top_eq_pow A ℓ, lattice_map_transform_properties.lattice_map_bot_is_bot A ℓ, lattice_map_transform_properties.lattice_map_inf_commutativity A ℓ t S, lattice_map_transform_properties.lattice_map_le_map_of_transformed A ℓ t S⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
