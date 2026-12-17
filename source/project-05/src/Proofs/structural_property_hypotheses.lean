module
public import Proofs.mean_log_abs_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_bound_norm_decomposition
open NumberField Module TopologicalSpace proper_integral_group_object_etale_derivations_galois_spectrum

theorem structural_property_under_hypotheses (hW : support_finiteness_on_divisor_complement) (hU : proper_closed_generic_point_regularity) (hS : place_restriction_ramification)
    (h : height_bound_with_degree_valuation_wronskian_derivation_main_2) : height_bound_with_sum_divisor_valuation_wronskian_derivation_main_2 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, zero_set_exists, h_prod_bound_2⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_subvariety_prop, analytic_const_impl⟩ := exists_closed_subvariety_containing_divisor hU D Z₀ zero_set_exists
  refine ⟨Z, morphism_evaluation_at_points, fun S def_index_map discr_log_bound_height_bound_monomial_system lambda_slope h_main_goal h_log_d_le_e inverse_in_a_prime => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h_prod_bound_2 def_index_map lambda_slope (fun _ => discr_log_bound_height_bound_monomial_system) h_main_goal inverse_in_a_prime (fun _ => h_log_d_le_e)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have h_product_bound_4 : P.pt ∉ D.singular_locus := fun hx => hP (analytic_const_impl hx)
  obtain ⟨T, hTS, hT⟩ := finsum_eq_finset_sum_height_bound_norm_decomposition (hW k V D discr_log_bound_height_bound_monomial_system h_log_d_le_e F P h_product_bound_4)
    (fun w : theory_with_continuous_lub F => ∃ v ∈ S, w.place_compatible v)
  have key := hC₀ F hF P (fun hx => hP (h_subvariety_prop hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => discr_log_bound_height_bound_monomial_system F P w - w.place_weight_place_norm_weight_bound), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.place_weight_place_norm_weight_bound) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have h_sum_split : discr_log_bound_height_bound_monomial_system.normalized_sum_split_places P S = (∑ w ∈ T, discr_log_bound_height_bound_monomial_system F P w) / finrank k F := by
    rw [real_valued_invariant.normalized_sum_split_places, hT]
  rw [h_sum_split]
  linarith

end bounded_height_framework.distance_completeness.height_bound_norm_decomposition
