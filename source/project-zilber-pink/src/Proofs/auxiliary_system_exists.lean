import Proofs.jacobian_criterion_height
import Proofs.jacobian_partial_derivative
import Proofs.lifted_polynomial_coeff_bounds

namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices lifted_polynomial_coefficient_bounds

theorem auxiliary_system_construction_holds : auxiliary_system_construction := by
  intro k _ _ d g e N 𝓛 c a v ξ he h_surjective_family hg hS boolean_component_weight hξ ha
  have hr : 𝓛.s + matrix_full_rank 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (non_exceptional_indices 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (nonvanishing_indices a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [matrix_full_rank, diophantine_approximation_bounds, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (new_structure_instance 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (new_structure_instance 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨matrix_full_rank 𝓛 a ξ, new_structure_instance 𝓛 a ξ, c, pointwise_algebraic_independence_and_height_bound 𝓛 a ξ, transformed_matrix 𝓛 a ξ v, transformed_matrix 𝓛 a ξ v,
    fun z => .inr ((combined_index_equiv_fin 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    degree_bound_lifted_polynomial_coefficient_bounds_3 𝓛 a ξ hg h_surjective_family hξ, rfl, ?_, rfl, fun z => ⟨by simp [pointwise_algebraic_independence_and_height_bound, evaluation_map_lifted_polynomial_coefficient_bounds], fun j => by
      simp [transformed_matrix, matrix_row_map]⟩, chart_map_represented_by_polynomial 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := nonvanishing_of_nonzero_coefficients ξ ha
      zero := fun i => lifted_delta_maps_to_zero ξ c hS (combined_index_equiv_fin 𝓛 a ξ i)
      h_det_ne_zero_7 := aeval_result_nonzero ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => orthogonality_lifted_polynomial_coefficient_bounds ξ c boolean_component_weight i (combined_index_equiv_fin 𝓛 a ξ m)
      rational_independence_exponentiation := fun i j => rfl
      shift_le_2 := fun i => ⟨fun m => orthogonality_lifted_polynomial_coefficient_bounds ξ c boolean_component_weight i (combined_index_equiv_fin 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end bounded_height_framework.field_jacobian_criterion_main
