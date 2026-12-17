module
public import Proofs.interpolation_swap_structure

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_evaluation_and_degree_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem c0_maps_to_X : tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀ = tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X := by
  have hX : tangent_cone_condition.D.def_height_bounds_and_constructions_4 tangent_cone_condition.D.c₀ = X x := by
    funext o
    have h0 : tangent_cone_condition.D.ul tangent_cone_condition.D.c₀ = 0 := tangent_cone_condition.D.ul_c0_eq_zero
    show add_basis_repr_to_zmod _ (tangent_cone_condition.D.theta_automorphic_forms.X o) (tangent_cone_condition.D.ul tangent_cone_condition.D.c₀ * _) = X x o
    rw [h0, zero_mul, tangent_cone_condition.hD.2.2.1]
    funext j
    simp [add_basis_repr_to_zmod, basis_repr_to_zmod]
  show tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 (Function.update X x (tangent_cone_condition.D.def_height_bounds_and_constructions_4 tangent_cone_condition.D.c₀)) = tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X
  rw [hX, Function.update_eq_self]

end weight_evaluation_and_degree_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
