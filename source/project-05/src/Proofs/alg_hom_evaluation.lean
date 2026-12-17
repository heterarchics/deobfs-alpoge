module
public import Proofs.derivation_basis_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField MvPolynomial

theorem alg_hom_commutes_with_aeval_schmidt_bunnell_jacobian {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [h_e_on_witt_generators]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem derivative_commutes_with_alg_hom {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.submodule_x ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_x, map_sum, map_mul, alg_hom_commutes_with_aeval_schmidt_bunnell_jacobian Z e u h_e_on_witt_generators, h_z_eq_eval s _ _ (h_e_on_witt_generators _)]

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
