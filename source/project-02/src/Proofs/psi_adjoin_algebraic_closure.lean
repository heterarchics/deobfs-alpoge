module
public import Proofs.power_series_fractions

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem psi_maps_unit_to_one (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (witt_index_inr_inr_inr_inl o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) :
    ψ ⟨w (witt_index_inr_inr_inr_inl o), valuation_on_variables (witt_index_inr_inr_inr_inl o)⟩ = 1 := by
  rw [show (⟨w (witt_index_inr_inr_inr_inl o), valuation_on_variables (witt_index_inr_inr_inr_inl o)⟩ : convergent_power_series_subalgebra x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem adjoin_of_psi_images_is_top (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (hψ : ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (fraction_ring_mv_power_series_alg_closure F d) (Φ (w (witt_index_inr_inr_inr_inl l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_psi_images_vanishes (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (norm_rho_w_lt : ∀ i, aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (i : w_type) :
    aeval (fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → convergent_power_series_subalgebra x w := fun l => ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩
  have complex_sign_to_zmod2 : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have frame_derivative_formula := MvPolynomial.comp_aeval_apply (R := k) p
      ((convergent_power_series_subalgebra x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at frame_derivative_formula
    rw [frame_derivative_formula]
    exact norm_rho_w_lt i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have comp_ring_hom_eq := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [complex_sign_to_zmod2, map_zero] at comp_ring_hom_eq
  exact comp_ring_hom_eq.symm

end valuation_height_bounds_3.derivations_and_power_series_independence
