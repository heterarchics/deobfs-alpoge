module
public import Proofs.power_series_fractions

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem eval_zero_from_aeval_zero
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_cross_block : z o = 1)
    (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_zero : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (hψ : ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f))
    (G : MvPolynomial (Fin (r + 1)) (AlgebraicClosure F))
    (hG : aeval (fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩) G = 0) :
    eval (fun l => algebraMap F (AlgebraicClosure F) (z l) /
      algebraMap F (AlgebraicClosure F) (z o)) G = 0 := by
  set E := AlgebraicClosure F
  set A := MvPowerSeries (Fin d) E
  set M := fraction_ring_mv_power_series_alg_closure F d
  have h1 : aeval (fun l => algebraMap A M (Φ (w (witt_index_inr_inr_inr_inl l)))) G = 0 := by
    have h := congrArg (IntermediateField.val (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)) hG
    rw [map_zero, comp_aeval_apply] at h
    simpa only [IntermediateField.coe_val, hψ] using h
  have h2 : aeval (fun l => Φ (w (witt_index_inr_inr_inr_inl l))) G = 0 := by
    apply IsFractionRing.injective A M
    rw [map_zero, ← h1]
    exact comp_aeval_apply _ (IsScalarTower.toAlgHom E A M) G
  have h3 := congrArg (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)) h2
  rw [map_aeval, map_zero] at h3
  have hc : (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)).comp (algebraMap E A) =
      RingHom.id E := by
    ext a
    simp [A, MvPowerSeries.algebraMap_apply]
  rw [hc] at h3
  simp only [coe_eval₂Hom, phi_zero, hw0, hxc] at h3
  simp only [h_cross_block, map_one, div_one]
  exact h3

end valuation_height_bounds_3.derivations_and_power_series_independence
