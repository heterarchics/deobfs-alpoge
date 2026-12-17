import Proofs.weighted_degree_support
import Proofs.witt_filtration_frobenius

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem opaque_proposition_instance : lift_preserves_prop_i_bounded_complexity_framework_2 := by
  intro h_intro_var_25 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_3 hθ hN hQ hω z
  refine ideal_membership_iff_vanishing_derivatives.2 fun I hI => ?_
  have total_coeff_degree : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ) a ha).trans (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ bound_d_n_M d n M) →
      D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_open_superlevel_iff.2 fun a ha => by
    have h1 := mem_open_superlevel_iff.1 (derivative_reduces_weight I (hω ω h)) a ha
    have h2 : dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions T) a ≤ dual_vector_sum_formula p 1 a := weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (frobenius_twist_weight_rename.frobenius_twist_def p n K dep Ξ) (D p K I Q) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun d n) K 1 (M * θ) :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (frobenius_twist_weight_rename.evaluation_filtration_bound_frobenius_twist_weight_rename hn h_stabilizer_3 total_coeff_degree) a ha).trans hN
  have h0 := h_intro_var_25 d n M p hp K θ _ hθ hsub fun ω h => frobenius_twist_weight_rename.eval_preserves_membership_under_dep_bound hn ω (hind ω h)
  rw [← frobenius_twist_weight_rename.ev_of_frobenius_twist hn z, h0, map_zero]

end bounded_height_framework.weighted_degree_support
