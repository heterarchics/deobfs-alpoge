module
public import Proofs.power_series_fractions
public import Proofs.mv_power_series_constant

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem pderiv_algebra_map_constant_coefficient [CharZero F] (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (param_bound_2 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_zero : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (phi_in_coset : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t f))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (hψ : ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f))
    (g : convergent_power_series_subalgebra x w)
    (hg : ∀ j, ∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [phi_in_coset, hg j, map_zero]
  have hc := constant_if_zero_derivatives (Φ (g : MvPowerSeries T F)) hD
  rw [phi_zero] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end valuation_height_bounds_4.derivations_and_power_series_independence
