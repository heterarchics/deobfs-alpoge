module
public import Proofs.torsion_bound_weierstrass
public import Proofs.curve_point_map

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem weierstrass_curve_base_change_map {F : Type} [Field F]
    (F' : IntermediateField F (AlgebraicClosure F)) (W : WeierstrassCurve F)
    (φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F') :
    (W.baseChange (AlgebraicClosure F)).map (φ : AlgebraicClosure F →+* AlgebraicClosure F') =
      (W.baseChange F').baseChange (AlgebraicClosure F') := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [IsScalarTower.algebraMap_apply F F' (AlgebraicClosure F) x]
  exact φ.commutes _

theorem weierstrass_curve_torsion_bound {B : ℕ → ℕ} (hB : add_order_bound_j_invariant_torsion B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : cm_by_integer_multiplication W)
    (F' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F F'] (T : weierstrass_points_algebraic_closure W)
    (hT : ∀ σ ∈ F'.fixingSubgroup, galois_action_morphism_group W σ T ∈ AddSubgroup.zmultiples T) {m : ℕ}
    (hm : finrank ℚ F * finrank F F' ≤ m) : addOrderOf T ≤ B m := by
  let : NumberField F' := NumberField.of_module_finite F F'
  have : IsAlgClosure F' (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F' :=
    IsAlgClosure.equiv F' (AlgebraicClosure F) (AlgebraicClosure F')
  let W' : WeierstrassCurve F' := W.baseChange F'
  let P : weierstrass_points_algebraic_closure W →+ weierstrass_points_algebraic_closure W' :=
    point_map_of_curve_eq (φ : AlgebraicClosure F →+* AlgebraicClosure F') (weierstrass_curve_base_change_map F' W φ)
  have delta_ne_zero_5 : W'.Δ ≠ 0 := by
    simp only [W', WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hW' : cm_by_integer_multiplication W' := by
    change cm_by_integer_multiplication (W.map (algebraMap F F'))
    intro τ L hL α hα
    rw [WeierstrassCurve.map_map] at hL
    exact hW (τ.comp (algebraMap F F')) L hL α hα
  have total_coeff_degree : finrank ℚ F' ≤ m := by
    rwa [Module.finrank_mul_finrank ℚ F F'] at hm
  have hact : ∀ τ, galois_action_morphism_group W' τ (P T) ∈ AddSubgroup.zmultiples (P T) := by
    intro τ
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      (φ.trans (τ.trans φ.symm)).restrictScalars F
    have hσ : σ ∈ F'.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change φ.symm (τ (φ (algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩))) =
        algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩
      rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    have hcomm : ∀ Q, galois_action_morphism_group W' τ (P Q) = P (galois_action_morphism_group W σ Q) := by
      rintro (_ | ⟨x, y, h⟩)
      · change galois_action_morphism_group W' τ (P 0) = P (galois_action_morphism_group W σ 0)
        simp only [map_zero]
      · obtain ⟨h₁, e₁⟩ := nonsingular_preserved_under_curve_map (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (weierstrass_curve_base_change_map F' W φ) h
        simp only [P, galois_action_morphism_group, WeierstrassCurve.Affine.Point.map_some, e₁]
        generalize_proofs _ _ _ _ _ h₂
        obtain ⟨_, e₂⟩ := nonsingular_preserved_under_curve_map (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (weierstrass_curve_base_change_map F' W φ) h₂
        rw [e₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨(φ.apply_symm_apply _).symm, (φ.apply_symm_apply _).symm⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hT σ hσ)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hcomm, ← hk, map_zsmul]⟩
  have hP := hB F' W' (P T) m delta_ne_zero_5 hW' total_coeff_degree hact
  rwa [addOrderOf_injective P (point_map_injective_valuation_height_bounds_5_3 _ _) T] at hP

end valuation_height_bounds_4.entropy_structure
