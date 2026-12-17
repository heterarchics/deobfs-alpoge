module
public import Proofs.aeval_series_convergence
public import Proofs.derivation_adjoin_uniqueness
public import Proofs.derivation_fraction_ring

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem derivation_extension_from_power_series (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (param_bound_2 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, formally_rational_at_point x w (param_bound_2 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_in_coset : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t f))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (hψ : ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        sum_product_convergence (hcU j) fun t =>
          (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    derivation_extends_to_fraction_ring_derivations_and_power_series_independence (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : convergent_power_series_subalgebra x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (fraction_ring_mv_power_series_alg_closure F d) (Φ f)) =
        (ψ ⟨∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          sum_product_convergence (hcU j) fun t =>
            (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩ : fraction_ring_mv_power_series_alg_closure F d) := by
    intro j f
    rw [hD, phi_in_coset, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (fraction_ring_mv_power_series_alg_closure F d) (Φ (w (witt_index_inr_inr_inr_inl l))), D j s ∈ intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => derivation_restricts_to_adjoin_derivations_and_power_series_independence (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end valuation_height_bounds_4.derivations_and_power_series_independence
