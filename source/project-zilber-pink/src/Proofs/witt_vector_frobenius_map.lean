module
public import Proofs.witt_vector_weighted_span

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def evaluation_submodule_witt_vector_filtration_and_weighted_graded {ι κ : Type} (w : ℝ) (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) : Submodule K (local_chart_data_theta_series_lie_algebra K n ι) :=
  (weight_eq_submodule p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def witt_vector_inl_embedding : WittVector p (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) := witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) den

def witt_vector_right_component : triplet_structure p (α ⊕ β) (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -witt_partial_sum n (witt_vector_inl_embedding p K n den)

def frobenius_like_linear_map [Finite α] [Finite β] (t : ℕ) : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₗ[K] local_chart_data_theta_series_lie_algebra K n (α ⊕ β) :=
  ∑ I ∈ strict_weight_filter p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((witt_vector_inl_embedding p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - finsupp_p_weight p I)) *
      ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end bounded_height_framework.height_bound_implications.principal_element_conditions
