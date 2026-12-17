module
public import Proofs.witt_vector_filtration_6

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.rational_point_def bounded_height_framework.height_bound_implications.Core

theorem combined_witt_filtration_bounds : combined_witt_filtration_lemmas := by
  intro hInv polynomial_evaluation_main_result poly_eval_hypothesis p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (witt_vector_inl_embedding p K n (β := β) den).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (polynomial_evaluation_main_result p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have one_point_weighted_sum_probabilistic_independence_bounds := fun j hj => (hInv p K n (α ⊕ β) 1 c (witt_vector_inl_embedding p K n (β := β) den) hD j hj).2
  exact poly_eval_hypothesis p K n (α ⊕ β) β (rel p K n den num) l (-witt_partial_sum n (witt_vector_inl_embedding p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) one_point_weighted_sum_probabilistic_independence_bounds j hj

end bounded_height_framework.height_bound_implications.principal_element_conditions
