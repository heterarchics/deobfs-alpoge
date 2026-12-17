module
public import Proofs.weierstrass_isogeny_lattice
public import Proofs.weierstrass_torsion_det

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
theorem galois_action_on_torsion_determinant (rank_bound_inequality : weierstrass_torsion_det_relation) (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) {K L : Type}
    [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    (W : WeierstrassCurve K) (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (ζ : L)
    (hζ : IsPrimitiveRoot ζ p) (σ : L ≃ₐ[K] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
      e (M.mulVec v)) : σ ζ = ζ ^ M.det.val := by
  obtain ⟨he, -⟩ := he
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W) ι
  have hΦ : Function.Injective Φ := WeierstrassCurve.Affine.Point.map_injective _
  let e' : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W := Φ.comp e
  have h_selector_def (v : Fin 2 → ZMod p) : p • v = 0 := by
    ext i
    simp [nsmul_eq_mul]
  obtain ⟨e₀, ⟨he₀, hr₀⟩, -⟩ := h_equivariant_perm K W p hW hp
  let g : (Fin 2 → ZMod p) ≃ {T : weierstrass_points_algebraic_closure W // p • T = 0} :=
    Equiv.ofBijective (fun v => ⟨e₀ v, by rw [← map_nsmul, h_selector_def, map_zero]⟩)
      ⟨fun v w h => he₀ (congrArg Subtype.val h), fun T => by
        obtain ⟨v, boolean_component_weight⟩ := hr₀ T.1 T.2
        exact ⟨v, Subtype.ext boolean_component_weight⟩⟩
  let f : (Fin 2 → ZMod p) → {T : weierstrass_points_algebraic_closure W // p • T = 0} :=
    fun v => ⟨e' v, by rw [← map_nsmul, h_selector_def, map_zero]⟩
  have hf : Function.Injective f := fun v w h => he (hΦ (congrArg Subtype.val h))
  have hgf : Function.Surjective (g.symm ∘ f) :=
    Finite.injective_iff_surjective.1 (g.symm.injective.comp hf)
  have coroot_commutes_with_other_e : full_p_torsion_embedding W p e' := by
    refine ⟨fun v w h => he (hΦ h), fun T hT => ?_⟩
    obtain ⟨v, boolean_component_weight⟩ := hgf (g.symm ⟨T, hT⟩)
    exact ⟨v, congrArg Subtype.val (g.symm.injective boolean_component_weight)⟩
  let _ : Algebra L (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ.liftNormal (AlgebraicClosure K)
  have hτ (x : L) : τ (ι x) = ι (σ x) := σ.liftNormal_commutes (AlgebraicClosure K) x
  have hcomp : (τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp ι =
      ι.comp (σ : L →ₐ[K] L) := AlgHom.ext hτ
  have hact (v : Fin 2 → ZMod p) : galois_action_on_weierstrass_points W τ (e' v) = e' (M.mulVec v) := by
    change WeierstrassCurve.Affine.Point.map (W' := W)
      (τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) (Φ (e v)) = Φ (e (M.mulVec v))
    rw [WeierstrassCurve.Affine.Point.map_map, hcomp, ← WeierstrassCurve.Affine.Point.map_map, hM]
  have key := rank_bound_inequality K W p hW e' coroot_commutes_with_other_e (ι ζ) (hζ.map_of_injective ι.injective) τ M hact
  exact ι.injective ((hτ ζ).symm.trans (key.trans (map_pow ι ζ _).symm))

end valuation_height_bounds_3
