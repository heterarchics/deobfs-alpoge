module
public import Proofs.valuation_wronskian_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_bound_norm_decomposition
open NumberField Module TopologicalSpace proper_integral_group_object_etale_derivations_galois_spectrum

theorem implies_height_bound_with_log_discriminant (h : height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2) : height_bound_universal := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, morphism_evaluation_at_points, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, morphism_evaluation_at_points, fun F _ _ _ S def_index_map discr_log_bound_height_bound_monomial_system lambda_slope hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H def_index_map lambda_slope (fun _ => discr_log_bound_height_bound_monomial_system) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.place_weight_place_norm_weight_bound) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => discr_log_bound_height_bound_monomial_system F P w - theory_with_continuous_lub.place_weight_place_norm_weight_bound w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end bounded_height_framework.distance_completeness.height_bound_norm_decomposition
