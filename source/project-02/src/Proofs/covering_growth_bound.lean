import Proofs.fiber_sum_analytic_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem prop_implies_ef_implies_g : covering_and_growth_bound_implies_local_bound := by
  intro sh lm n X _ U ι _ f m poly_family r b hU hf hr hb ξ
  have h₀ := hb poly_family (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => cone_squared_norm_nonnegativity _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [fiber_empty_when_discriminant_vanishes hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - poly_family‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - poly_family‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have alternative_bound_from_bundle_holds : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - poly_family) with frame_derivative_formula
  have v_none_eq_x : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [frame_derivative_formula, norm_smul, norm_inv, alternative_bound_from_bundle_holds, ht]
    field_simp
  have opaque_X_property_from_group_data : ∀ s : ℂ, ‖s‖ ≤ 1 → poly_family + s • v ∈ closedBall poly_family r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, v_none_eq_x]
    exact mul_le_of_le_one_left hr.le hs
  have he : poly_family + (t : ℂ) • v = ξ := by rw [frame_derivative_formula, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := fiber_sum_analytic_growth.zero_set_of_polynomial_along_line_is_finite h₀.1 v
  obtain ⟨C, hC⟩ := fiber_sum_analytic_growth.polynomial_growth_bound_on_fiber_sum sh hU hf poly_family v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.fiber_of_p (poly_family + s • v), max_abs_value f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (opaque_X_property_from_group_data s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => fiber_sum_analytic_growth.local_analytic_representation_of_sum sh hU (fun i => (hf i).1) poly_family v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (opaque_X_property_from_group_data s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (alternative_bound_from_bundle_holds.symm ▸ ht₁)
  rwa [he, alternative_bound_from_bundle_holds, ← max_eq_right ht₁] at key

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
