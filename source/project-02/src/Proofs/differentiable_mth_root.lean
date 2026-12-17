import Mathlib

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.smooth_approximation_tools_2.covering_map_topology.differentiable_mth_root

theorem differentiable_mth_root_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (house_pow_le_pow_house : ∀ ξ ∈ O, h ξ ^ m = G ξ) (kernel_nonzero : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have h_pos_expr_2 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply kernel_nonzero ξ hξ
    rw [← house_pow_le_pow_house ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have moller_character_formula : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero h_pos_expr_2 (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse moller_character_formula
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ moller_character_formula ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← house_pow_le_pow_house ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ moller_character_formula) (G ξ) := by
    have := (hd.to_localInverse moller_character_formula).hasDerivAt.differentiableAt
    rwa [house_pow_le_pow_house ξ hξ] at this
  have h_log_height_bound_15 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ h_log_height_bound_15).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2).differentiableWithinAt

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.smooth_approximation_tools_2.covering_map_topology.differentiable_mth_root
