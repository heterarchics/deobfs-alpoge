import Proofs.good_valuation_transfer
import Proofs.universal_hom_poly_system
import Proofs.homogeneous_valuation_transfer
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
open MvPolynomial Module

theorem height_bound_from_four_hypotheses : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → mordell_heights_and_laurent_derivatives → uniform_specialization_over_algebraically_closed → height_bound_property_ambient_hypotheses_valuation_transfer := by
  intro o gl_integral_lift hy pointwise_subset_of_family_eq N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw nested_aeval_evaluation_map tr rel_iff_char_equiv
  obtain ⟨t, χ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := hy n p _ R' _ tr rel_iff_char_equiv
  obtain ⟨T, param_power, hT⟩ := pointwise_subset_of_family_eq N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) nested_aeval_evaluation_map t1 bound_on_bind_one_pow_height_bound_parameters
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := param_power.to_subtype
  obtain ⟨v, ratio_le_sum_cross⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.lift_to_QD K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.height_bound_expression_valuation_height_bounds_5 p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, image_in_domain, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := state_sequence_bound.ring_homomorphism_extension_universal_homogeneous_polynomial_system (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => image_in_domain (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, det_valuation⟩, up⟩ := (gl_integral_lift N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have eta2_over_eta3_cubed := (up R₂ j g2 det_valuation).1
  have bounded_height_and_index_main_implication : span_2 ψ (span_2 μ G) = span_2 (algebraMap F L) (ef G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have nonzero_weight_existence_main_implication_chains_2 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) phi_preserves_sum_condition)
  obtain ⟨t', box_power, box_scalar_multiple⟩ := hT A (span_2 μ G) (map ν χ) L R₂ ψ _ (fun z m => image_in_domain (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) nonzero_weight_existence_main_implication_chains_2 (bounded_height_and_index_main_implication.symm ▸ eta2_over_eta3_cubed)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), eta2_over_eta3_cubed, box_power,
    ne_zero_iff.2 ⟨β, ?_⟩, box_scalar_multiple, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← nonzero_weight_existence_main_implication_chains_2, coeff_map] at ratio_le_sum_cross
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, image_in_domain (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext ratio_le_sum_cross)).trans (map_one ψ)))
  rw [map_map, bounded_rational_projection_from_linear_map, coeff_map]
  by_cases a : α ∈ χ.support
  · exact derivation_frame_existence.gl_lift_degree_bounds.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.height_bound_14 F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (derivation_frame_existence.gl_lift_degree_bounds.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact derivation_frame_existence.gl_lift_degree_bounds.up derivation_frame_existence.gl_lift_degree_bounds.zero_2 (derivation_frame_existence.gl_lift_degree_bounds.one_2 H1 (by omega))

end ideal_saturation_main_theorems.B
