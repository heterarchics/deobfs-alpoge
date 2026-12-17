module
public import Proofs.gaussian_theta_kernel_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory

private lemma complex_norm_mul_squared (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem triple_implication_chain_gaussian_theta_transformations : triple_implication_to_measure_bound := by
  intro h_product_bound_4 hCA hm_applied g M hM L _ F _ _ ρ s τ σ ε m c hτ hε existence_of_differentiable_determinant_function hhom nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat eventually_near_zero hc
  obtain ⟨U, X, H, hU, hX, hH, h_diff_determinant, h_cone_admissibility⟩ :=
    hm_applied g M hM L F ρ s τ σ ε m hτ hε existence_of_differentiable_determinant_function hhom nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat eventually_near_zero
  have hA : MeasurableSet (shifted_box_set τ M) := (h_product_bound_4 g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ shifted_box_set τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae h_diff_determinant,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [complex_norm_mul_squared, hd hu.1, hcu]
  calc m.embedding_weight_integral s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ shifted_box_set τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono h_cone_admissibility
    _ ≤ ∫⁻ u in U ∩ shifted_box_set τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (shifted_box_set τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ shifted_box_set τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ shifted_box_set τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (shifted_box_set τ M) :=
        by gcongr; exact Set.inter_subset_right

end bounded_height_framework_2.gaussian_theta_transformations
