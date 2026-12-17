import Proofs.bounded_height_implication_2
import Proofs.additive_subgroup_transfer
import Proofs.homogeneous_vanishing_height
import Proofs.primitive_element_transfer
import Proofs.field_log_height_extend

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main

open implies_opaque_from_opaque finite_place_norm_bounds_2 primitive_element_and_adjoin_construction in
theorem implies_alpha_property_abelian_variety_computability_2 : primitive_element_and_adjoin_construction := by
  classical
  intro model_bounded_2 cut presentation main_result_180 intro_param α h K _ A r c X hX
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  obtain ⟨g, θ, h_condition_5, h_closed_bound, h_card_mul_bound⟩ := exists_doubling_bound ω G σ
  have hirr := empty_set_implies main_result_180 hρ hΛ hf
  obtain ⟨cyclotomic_field_class, _, _, o, ξ, h_inr_eq_one, gauge_condition, hadj, hξ⟩ := surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) hρ hirr
  have hgen := evaluation_vector_satisfies_good_point (ω := ω) hρ hΛ h_inr_eq_one gauge_condition hadj fun q m hq =>
    homogeneous_vanishing_equivalence hρ hirr h_inr_eq_one hξ hq
  refine ⟨g, fun d => (intro_param K r (Fin n) ρ ω G (α (g + d)) hypothesis_bundle_discriminant_height_main).toFinset.image (preimage_indices f),
    fun F _ exp_upper_bound P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  have : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have mul_le_mul_right_6 : (m • f (.ofMul P)).compatibility_condition_extension_data_boundedness fun l => algebraMap F hypothesis_bundle_discriminant_height_main (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, h_height_bound_16, total_coeff_degree, h_approx_bound_16⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    h_condition_5 h_closed_bound cyclotomic_field_class o ξ hgen σ h_total_coeff_4 h_card_mul_bound F hypothesis_bundle_discriminant_height_main (f (.ofMul P)) m z ((membership_iff_range_subset hf hσ P).2 hP) hm mul_le_mul_right_6
  obtain ⟨F'', _, y'', extend_field_log_height, h_destructured_2, hrank, h_log_height_sum⟩ := extend_field_preserve_log_height F' y
  have lin_indep : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨preimage_indices f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    extend_field_log_height, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [lin_indep]
    simpa only [h_destructured_2] using hQ
  · rw [mem_preimage_iff_x, ofMul_mul, map_add, ofMul_inv, map_neg, lin_indep, neg_add_eq_sub]
    exact hPQ
  · rw [← membership_iff_range_subset hf hσ, ofMul_mul, map_add, lin_indep]
    exact h_height_bound_16 _ ((mem_preimage_iff_x f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ total_coeff_degree
  · rw [h_log_height_sum]
    exact h_approx_bound_16

end abelian_variety_computability
