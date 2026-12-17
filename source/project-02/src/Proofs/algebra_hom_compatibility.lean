module
public import Proofs.power_series_fractions

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open MvPolynomial

private theorem algebra_map_constant_in_set {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {witt_index_inr_inr_inr_inl : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)} (c : F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (fraction_ring_mv_power_series_alg_closure F d)
      (Φ (algebraMap F (MvPowerSeries T F) c)) ∈ intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (fraction_ring_mv_power_series_alg_closure F d)]
  exact IntermediateField.algebraMap_mem _ _

private theorem aeval_preserves_set_membership {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {witt_index_inr_inr_inr_inl : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)}
    (hw : ∀ i, algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (fraction_ring_mv_power_series_alg_closure F d)
      (Φ (w i)) ∈ intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (P : MvPolynomial ι F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (fraction_ring_mv_power_series_alg_closure F d)
      (Φ (aeval w P)) ∈ intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact algebra_map_constant_in_set a
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, aeval_X]
    exact mul_mem hp (hw i)

theorem existence_of_compatible_algebra_homomorphism {ι T F : Type} [Field F] {r d : ℕ} {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (hcov : ∀ i, i = n_dim ∨ ∃ l, i = witt_index_inr_inr_inr_inl l)
    (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_zero : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f)) :
    ∃ ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl,
      ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f) := by
  set A := MvPowerSeries (Fin d) (AlgebraicClosure F)
  set M := fraction_ring_mv_power_series_alg_closure F d
  have hmem : ∀ i, algebraMap A M (Φ (w i)) ∈ intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := by
    intro i
    rcases hcov i with rfl | ⟨l, rfl⟩
    · rw [wt_eq_prod_formula]
      exact algebra_map_constant_in_set _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hreg : ∀ f : convergent_power_series_subalgebra x w, algebraMap A M (Φ f) ∈ intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := by
    rintro ⟨f, G, H, hH, hGH⟩
    have h_eval_bound_4 : algebraMap A M (Φ (aeval w H)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A M)]
      intro h0
      have hc := phi_zero (aeval w H)
      rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
        at hc
      apply hH
      rw [← constant_coeff_mul_aeval hw0 (f := aeval w H) (G := H) (H := 1)
        (by simp), hc, zero_mul]
    have hq : algebraMap A M (Φ f) =
        algebraMap A M (Φ (aeval w G)) / algebraMap A M (Φ (aeval w H)) := by
      rw [eq_div_iff h_eval_bound_4, ← map_mul, ← map_mul, hGH]
    change algebraMap A M (Φ f) ∈ _
    rw [hq]
    exact div_mem (aeval_preserves_set_membership hmem G) (aeval_preserves_set_membership hmem H)
  refine ⟨{ toFun := fun f => ⟨algebraMap A M (Φ f), hreg f⟩
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun f => rfl⟩
  · ext; simp
  · intro f g; ext; simp
  · ext; simp
  · intro f g; ext; simp
  · intro c; ext
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply]
    rfl

end valuation_height_bounds_3.derivations_and_power_series_independence
