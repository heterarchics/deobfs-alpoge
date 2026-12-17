import Proofs.graded_support_derivations
import Proofs.witt_vector_filtration

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem opaque_proposition_instance : lift_preserves_prop_i_bounded_complexity_framework_2 := by
  intro h_intro_var_33 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_15 hθ hN hQ hω z
  refine mem_weighted_ideal_iff_coeff_vanishing.2 fun I hI => ?_
  have total_coeff_degree : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (mem_set_div_grade I hQ) a ha).trans (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ bound_d_n_M d n M) →
      D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_open_superlevel_iff.2 fun a ha => by
    have h1 := mem_open_superlevel_iff.1 (derivative_weighted_ideal_bound I (hω ω h)) a ha
    have h2 : degree_2 p (coefficients_small_mod_p T) a ≤ degree_2 p 1 a := valuation_ring_monotone_in_bound (fun l => by unfold coefficients_small_mod_p; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (paulson_type_abbreviation.evaluated_family_in_kernel p n K dep Ξ) (D p K I Q) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun d n) K 1 (M * θ) :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (paulson_type_abbreviation.ev_filtration_bound hn h_stabilizer_15 total_coeff_degree) a ha).trans hN
  have h0 := h_intro_var_33 d n M p hp K θ _ hθ hsub fun ω h => paulson_type_abbreviation.ev_ball_membership hn ω (hind ω h)
  rw [← paulson_type_abbreviation.ev_compose_integer_eval hn z, h0, map_zero]

end bounded_height_framework.weighted_degree_support
