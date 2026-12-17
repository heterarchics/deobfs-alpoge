module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma identity_galois_fixes_affine_point {W : WeierstrassCurve F} (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) P = P := by
  cases P <;> rfl

private lemma identity_matrix_representation {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) : galois_action_on_torsion_valuation_height_bounds_5 e 1 1 := by
  intro v
  rw [identity_galois_fixes_affine_point, Matrix.one_mulVec]

private lemma weierstrass_curve_relation_mul {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ τ : L ≃ₐ[F] L}
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : galois_action_on_torsion_valuation_height_bounds_5 e σ M)
    (hτ : galois_action_on_torsion_valuation_height_bounds_5 e τ N) : galois_action_on_torsion_valuation_height_bounds_5 e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) := by
    ext x
    rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private lemma weierstrass_curve_relation_inv {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {g : GL (Fin 2) (ZMod p)} (hσ : galois_action_on_torsion_valuation_height_bounds_5 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    galois_action_on_torsion_valuation_height_bounds_5 e σ⁻¹ ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  intro v
  have boolean_component_weight : v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec
      (((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hc : ((σ⁻¹ : L ≃ₐ[F] L) : L →ₐ[F] L).comp (σ : L →ₐ[F] L) =
      ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) := by
    ext x
    exact σ.symm_apply_apply x
  conv_lhs => rw [boolean_component_weight, ← hσ, WeierstrassCurve.Affine.Point.map_map, hc, identity_galois_fixes_affine_point]

private lemma galois_torsion_image_surjective {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ galois_torsion_image_group e) :
    ∃ σ : L ≃ₐ[F] L, galois_action_on_torsion_valuation_height_bounds_5 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, identity_matrix_representation e⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨σ * τ, by rw [Units.val_mul]; exact weierstrass_curve_relation_mul hσ hτ⟩
  | inv x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    exact ⟨σ⁻¹, weierstrass_curve_relation_inv hσ⟩

private lemma full_p_torsion_embedding_transfer {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e₀ e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W} (h₀ : full_p_torsion_embedding W p e₀)
    (he : Function.Injective e) : full_p_torsion_embedding W p e := by
  have hsub : ∀ f : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W,
      Set.range f ⊆ {T | p • T = 0} := by
    rintro f _ ⟨v, rfl⟩
    have boolean_component_weight : p • v = 0 := by
      ext i
      simp
    simp only [Set.mem_ofPred_eq, ← map_nsmul, boolean_component_weight, map_zero]
  have h_range_eq_ker : Set.range e₀ = {T | p • T = 0} :=
    Set.Subset.antisymm (hsub e₀) fun T hT => h₀.2 T hT
  have heq : Set.range e = {T | p • T = 0} := by
    refine Set.eq_of_subset_of_ncard_le (hsub e) ?_ (h_range_eq_ker ▸ Set.finite_range e₀)
    rw [← h_range_eq_ker, Set.ncard_range_of_injective h₀.1, Set.ncard_range_of_injective he]
  refine ⟨he, fun T hT => ?_⟩
  have hT' : T ∈ Set.range e := by
    rw [heq]
    exact hT
  exact hT'

variable [NumberField F] [hL : NumberField L] [h_norm_bound_3 : FiniteDimensional F L] [IsGalois F L]
include hL h_norm_bound_3

theorem not_all_sl2_in_galois_torsion_image (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (coroot_commutes_with_other_e : ∀ T, p • T = 0 → T ∈ e.range) (h : ¬ galois_equivariant_torsion_embedding W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ galois_torsion_image_group e := by
  have _ := coroot_commutes_with_other_e
  have _ := hL
  have _ := h_norm_bound_3
  intro hs
  apply h
  obtain ⟨e₀, he₀, -⟩ := h_equivariant_perm F W p hΔ hp
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨(WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e,
    full_p_torsion_embedding_transfer he₀
      ((WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he), fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := galois_torsion_image_surjective (hs g)
  refine ⟨σ.liftNormal (AlgebraicClosure F), fun v => ?_⟩
  have hc : ((σ.liftNormal (AlgebraicClosure F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι = ι.comp (σ : L →ₐ[F] L) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  simp only [galois_action_on_weierstrass_points, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hc]
  rw [← WeierstrassCurve.Affine.Point.map_map, hσ v]
  rfl

end valuation_height_bounds_3
