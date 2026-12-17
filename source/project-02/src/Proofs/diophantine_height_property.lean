import Proofs.bounded_height_implication_2
import Proofs.primitive_element_transfer
import Proofs.idele_mth_root_surjective
import Proofs.field_extension_root_existence
import Proofs.height_chart_evaluation

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main

open root_existence_number_field abelian_variety_computability.implies_opaque_from_opaque implies_opaque_from_opaque in
theorem implies_alpha_beta_property_diophantine_geometry_main_3 : root_existence_number_field := by
  intro finite_level_property_holds model_bounded_2 presentation main_result_180 divisibility_closure_existence diophantine_approximation_statement_diophantine_geometry_main_3 finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_k_g_snd⟩ := diophantine_approximation_statement_diophantine_geometry_main_3 K G
  have gauss_valuation_on_polynomials : ∀ m : ℕ, m ≠ 0 → ∀ p : H.pointed_stalk_hom hypothesis_bundle_discriminant_height_main, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := exists_mth_root_in_idele_group finite_level_property_holds model_bounded_2 presentation main_result_180 divisibility_closure_existence K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := specializes_to_closed_has_generic_point divisibility_closure_existence hρ H span closed gauss_valuation_on_polynomials
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := h_k_g_snd X hX
  obtain ⟨g, θ, h_condition_5, h_closed_bound, bounded_dependence_14⟩ := abelian_variety_computability.primitive_element_and_adjoin_construction.exists_doubling_bound ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) hypothesis_bundle_discriminant_height_main
  refine ⟨g, (hfin.image (preimage_indices e)).toFinset, fun F _ exp_upper_bound P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  have : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, h_apply_27, hQ', hPQ, hon, total_coeff_degree, h_approx_bound_16⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    h_condition_5 h_closed_bound L o ζ hgen σ h_total_coeff_4 bounded_dependence_14 F hypothesis_bundle_discriminant_height_main z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨preimage_indices e H', (Set.Finite.mem_toFinset _).2 ⟨H', h_apply_27, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [mem_preimage_iff_x, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((mem_preimage_iff_x e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ total_coeff_degree
  · rw [← omega_eq_c_evaluation hΛ]
    exact h_approx_bound_16

end abelian_variety_computability.torque_structure
