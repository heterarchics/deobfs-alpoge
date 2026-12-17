import Proofs.graded_valuation_growth
import Proofs.abelian_variety_transfer
import Proofs.log_discriminant_height

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_3.derivation_height_main
  bounded_height_framework.V.algebraic_independence_bounding

open growth_function_bounds_and_valuation_monotonicity in
theorem transfer_property_two_abelian_variety_computability_3 : transfer_property_two_abelian_variety_computability_2 := by
  intro model_bounded_2 presentation main_result_180 G G' left_kernel_of_one_minus_eps resize approx g K _ θ A r c hc n σ e hn h_total_coeff_4 bounded_dependence_14 F _ h P z hz kernel_nonzero V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, h_condition_5, h_closed_bound, hgen, hf⟩ :=
    main_presentation_construction model_bounded_2 presentation main_result_180 resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have has_fderiv_series := (hf P _).2 hz
  have norm_nonneg_z : z ≠ 0 := fun h0 => has_fderiv_series.map_ne_zero_2 (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := has_fderiv_series.system_aeval_vanishing hρ i
    rw [show (fun l => (z l : hypothesis_bundle_discriminant_height_main)) = algebraMap F hypothesis_bundle_discriminant_height_main ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F hypothesis_bundle_discriminant_height_main).injective (h1.trans (map_zero _).symm)
  have hg := growth_fn_self_le left_kernel_of_one_minus_eps g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ h_condition_5 (group_valuation_monotone hg h_closed_bound) L o ζ hgen
    (Fin n) σ e h_total_coeff_4 (by rw [Fintype.card_fin]; omega) (fun i => monotone_in_L hg (bounded_dependence_14 i)) F z norm_nonneg_z hzρ kernel_nonzero V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.nonneg_log_discriminant F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast growth_function_composition_bound left_kernel_of_one_minus_eps g
  · exact_mod_cast growth_function_shifted_bound left_kernel_of_one_minus_eps g _

end abelian_variety_computability
