module
public import Proofs.weierstrass_parametrization_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open diophantine_approximation_height_bounds Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma point_some_eq_of_eq {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma point_map_compatibility [Algebra F hypothesis_bundle_discriminant_height_main] (W : WeierstrassCurve F)
    (σ : hypothesis_bundle_discriminant_height_main ≃ₐ[ℚ] hypothesis_bundle_discriminant_height_main) (h_choose_6 : hypothesis_bundle_discriminant_height_main ≃ₐ[F] hypothesis_bundle_discriminant_height_main) (hσ : ∀ x, h_choose_6 x = σ x)
    (P : (W.baseChange hypothesis_bundle_discriminant_height_main).toAffine.Point) :
    galois_conjugate_points σ P (Affine.Point.map (W' := W) (h_choose_6 : hypothesis_bundle_discriminant_height_main →ₐ[F] hypothesis_bundle_discriminant_height_main) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (h_choose_6 : hypothesis_bundle_discriminant_height_main →ₐ[F] hypothesis_bundle_discriminant_height_main)) h_choose_6.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, point_some_eq_of_eq _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma point_map_inverse {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact point_some_eq_of_eq _ _ (by simp) (by simp)

private lemma point_map_conjugation {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (h_choose_6 : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = h_choose_6)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (h_choose_6 : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma tower_finite_dimensional_torsion_rationality_and_weierstrass_parametrization [NumberField F] [Algebra F hypothesis_bundle_discriminant_height_main]
    [IsScalarTower ℚ F hypothesis_bundle_discriminant_height_main] (L : IntermediateField F hypothesis_bundle_discriminant_height_main) [FiniteDimensional F L] :
    FiniteDimensional ℚ (L.restrictScalars ℚ) ∧
      finrank ℚ (L.restrictScalars ℚ) = finrank ℚ F * finrank F L := by
  let φ : L.restrictScalars ℚ ≃ₗ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  exact ⟨φ.symm.finiteDimensional, φ.finrank_eq.trans (Module.finrank_mul_finrank ℚ F L).symm⟩

theorem field_bound_implication_main : field_bound_implication := by
  intro h_3 F _ _ ι W p _ e hp he h_deformation h_det_norm_lower_bound
  let _ : Algebra F hypothesis_bundle_discriminant_height_main := ι.toAlgebra
  have : IsScalarTower ℚ F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F hypothesis_bundle_discriminant_height_main :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] hypothesis_bundle_discriminant_height_main := IsAlgClosure.equiv F _ _
  let weierstrass_map : (W.map ι).toAffine.Point →+ weierstrass_points_algebraic_closure W :=
    Affine.Point.map (W' := W) (τ.symm : hypothesis_bundle_discriminant_height_main →ₐ[F] AlgebraicClosure F)
  let toA : weierstrass_points_algebraic_closure W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] hypothesis_bundle_discriminant_height_main)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (weierstrass_map P) = P := point_map_inverse W τ.symm
  have h_continuation : ∀ P, weierstrass_map (toA P) = P := point_map_inverse W τ
  let e₀ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W := weierstrass_map.comp e
  have product_valuation_bound_relation_valuation_construction : full_p_torsion_embedding W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := h_deformation (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show weierstrass_map (e a) = T by rw [ha, h_continuation]⟩
  obtain ⟨K₀, A, hfd, total_coeff_degree, hA, hact⟩ := h_3 F W p e₀ hp product_valuation_bound_relation_valuation_construction h_det_norm_lower_bound
  let L : IntermediateField F hypothesis_bundle_discriminant_height_main := K₀.map (τ : AlgebraicClosure F →ₐ[F] hypothesis_bundle_discriminant_height_main)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] hypothesis_bundle_discriminant_height_main)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] hypothesis_bundle_discriminant_height_main)).toLinearEquiv.finiteDimensional
  obtain ⟨h_specialization_2, hrk⟩ := tower_finite_dimensional_torsion_rationality_and_weierstrass_parametrization L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, h_specialization_2, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ total_coeff_degree
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let h_choose_6 : hypothesis_bundle_discriminant_height_main ≃ₐ[F] hypothesis_bundle_discriminant_height_main :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans h_choose_6).trans τ.symm
  have h_convolution : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : h_choose_6 (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ h_convolution
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (galois_action_morphism_group W σ₀ (weierstrass_map (e a))) = e (a ᵥ* g) := by
    rw [show galois_action_morphism_group W σ₀ (weierstrass_map (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] hypothesis_bundle_discriminant_height_main).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : hypothesis_bundle_discriminant_height_main →ₐ[F] AlgebraicClosure F) =
        (h_choose_6 : hypothesis_bundle_discriminant_height_main →ₐ[F] hypothesis_bundle_discriminant_height_main) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (galois_action_morphism_group W σ₀ (weierstrass_map (e a))) =
      Affine.Point.map (W' := W) (h_choose_6 : hypothesis_bundle_discriminant_height_main →ₐ[F] hypothesis_bundle_discriminant_height_main) (e a) :=
    point_map_conjugation W τ σ₀ h_choose_6 hcomp (e a)
  rw [← h1, h2]
  exact point_map_compatibility W σ h_choose_6 (fun _ => rfl) (e a)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
