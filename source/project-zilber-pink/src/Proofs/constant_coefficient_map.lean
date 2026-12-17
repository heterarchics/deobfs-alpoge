module
public import Proofs.interpolation_swap_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_evaluation_and_degree_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

theorem c0_maps_to_X : shift_le_out.U_linearity shift_le_out.D.c₀ = shift_le_out.good_tuple_approx.scaled_y0 X := by
  have hX : shift_le_out.D.def_height_bounds_and_constructions_4 shift_le_out.D.c₀ = X x := by
    funext o
    have h0 : shift_le_out.D.ul shift_le_out.D.c₀ = 0 := shift_le_out.D.ul_c0_eq_zero
    show add_basis_repr_to_zmod _ (shift_le_out.D.signed_divisors.X o) (shift_le_out.D.ul shift_le_out.D.c₀ * _) = X x o
    rw [h0, zero_mul, shift_le_out.hD.2.2.1]
    funext j
    simp [add_basis_repr_to_zmod, basis_repr_to_zmod]
  show shift_le_out.good_tuple_approx.scaled_y0 (Function.update X x (shift_le_out.D.def_height_bounds_and_constructions_4 shift_le_out.D.c₀)) = shift_le_out.good_tuple_approx.scaled_y0 X
  rw [hX, Function.update_eq_self]

end weight_evaluation_and_degree_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
