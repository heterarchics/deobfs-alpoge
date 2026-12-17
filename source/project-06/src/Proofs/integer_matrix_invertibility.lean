import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms Matrix

namespace integer_matrix_invertibility

theorem integer_matrix_injective_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem integer_matrix_invertible_over_field {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • matrix_map_int_to_ring F s) * matrix_map_int_to_ring F g = 1 := by
  have hmul : matrix_map_int_to_ring F s * matrix_map_int_to_ring F g = (c : F) • 1 := by
    calc matrix_map_int_to_ring F s * matrix_map_int_to_ring F g = matrix_map_int_to_ring F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end integer_matrix_invertibility

theorem zero_case_instance (zero : submodule_degree_invariance) : integer_matrix_invertibility := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_zero_locus_prop := A.dg.mapped_sub g S hS (integer_matrix_invertibility.integer_matrix_injective_mulVec hc hs)
  have nonvanishing_log_representation := mul_le_mul_of_nonneg_left (integer_matrix_height_bounds.log_abs_determinant_bound hq) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  rw [height_correction_term_height_correction_bilinear_congruence, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_bot_eq_bot (integer_matrix_invertibility.integer_matrix_invertible_over_field hc hs), inf_bot_eq, (zero A).1]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
