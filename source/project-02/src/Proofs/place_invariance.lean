import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem place_invariance_conclusion : place_invariance_main := by
  intro hr_applied h_norm_bound_4 F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (h_norm_bound_4 K X).2.2 Y
  have hcR : C.is_fixed F (Y.D X.x) := fun γ hγ => by rw [(hr_applied F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w exists_lift_with_decomposition => ⟨(hw w).2.2 _ (G w) (h1 w exists_lift_with_decomposition).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w exists_lift_with_decomposition).2 j γ hγ, hcR γ hγ]⟩, fun v frame_derivative_formula => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v frame_derivative_formula
  refine ⟨fun w exists_lift_with_decomposition a U ha imaginary_part_inequality => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w exists_lift_with_decomposition a U ha imaginary_part_inequality
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, h_siegel_exists, coeff_mul_hull, h_cb_witness, h_eventually_4⟩ := hB V hV
    have complexification_tensor_lift := (hw 1).2.1 _ θ coeff_mul_hull
    rw [pow_one] at complexification_tensor_lift
    refine ⟨θ * Y.D X.x, mul_ne_zero h_siegel_exists hc0, complexification_tensor_lift, fun w exists_lift_with_decomposition j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h_cb_witness w exists_lift_with_decomposition j
    · obtain ⟨h3, h4⟩ := h_eventually_4 hT
      refine ⟨fun w exists_lift_with_decomposition j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w exists_lift_with_decomposition j

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
