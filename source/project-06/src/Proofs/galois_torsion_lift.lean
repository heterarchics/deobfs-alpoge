module
public import Proofs.galois_extension_existence

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def weierstrass_torsion_points_set {F : Type} [Field F] {W : WeierstrassCurve F} :
    weierstrass_points_algebraic_closure W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma point_in_intermediate_field_range {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : weierstrass_points_algebraic_closure W)
    (hT : ∀ x ∈ weierstrass_torsion_points_set T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [weierstrass_torsion_points_set])
  have hy : y ∈ L := hT y (by simp [weierstrass_torsion_points_set])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem galois_torsion_lift (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (h_basis_ext_2 : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι h_basis_ext_2 = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨h_zero_smul, hfin, h_extra_38, hS⟩ := exists_galois_extension_containing_finset F
    (insert u (Finset.univ.biUnion fun a ↦ weierstrass_torsion_points_set (e a)))
  have : NumberField h_zero_smul := NumberField.of_module_finite F h_zero_smul
  let _ : DecidableEq h_zero_smul := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) h_zero_smul.val).range := fun a ↦
    point_in_intermediate_field_range h_zero_smul (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) h_zero_smul.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange h_zero_smul).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have h_cast_ne_zero : ∀ a, Affine.Point.map (W' := W) h_zero_smul.val (eL a) = e a := hg
  have e_injective_2 : Function.Injective eL := fun a b hab ↦ he (by rw [← h_cast_ne_zero, ← h_cast_ne_zero, hab])
  refine ⟨h_zero_smul, inferInstance, inferInstance, inferInstance, h_extra_38, h_zero_smul.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, h_cast_ne_zero, e_injective_2, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp h_zero_smul.val =
      h_zero_smul.val.comp (σ : h_zero_smul →ₐ[F] h_zero_smul) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : h_zero_smul →ₐ[F] h_zero_smul) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, h_cast_ne_zero, h_cast_ne_zero]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have h_trivial_ns : Function.Injective (Affine.Point.map (W' := W) (σ : h_zero_smul →ₐ[F] h_zero_smul)) :=
    Affine.Point.map_injective _
  exact ha (e_injective_2 (h_trivial_ns (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end valuation_height_bounds_3
