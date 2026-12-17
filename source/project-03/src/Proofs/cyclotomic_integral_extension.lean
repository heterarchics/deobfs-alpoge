import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace cyclotomic_and_scalar_extension

open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

def add_monoid_algebra_scalar_tensor_bialg_equiv (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    AddMonoidAlgebra K (Fin r → ℤ) ≃ₐc[K] K ⊗[k] AddMonoidAlgebra k (Fin r → ℤ) := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let ψ : AddMonoidAlgebra K (Fin r → ℤ) ≃ₐ[K] K ⊗[k] A :=
    (AddMonoidAlgebra.scalarTensorEquiv k K).symm
  have hψ : ∀ m, ψ.toAlgHom (AddMonoidAlgebra.single m 1) =
      (1 : K) ⊗ₜ AddMonoidAlgebra.single m 1 :=
    fun m => AddMonoidAlgebra.scalarTensorEquiv_symm_single m 1
  refine BialgEquiv.ofAlgEquiv ψ ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, hψ]
      simp only [Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul]
      erw [AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      simp
    · exact Subsingleton.elim _ _
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hψ]
      simp only [Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul]
      erw [AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single]
      simp [hψ]
    · exact Subsingleton.elim _ _
def group_scheme_scalar_extension_iso (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    map_graded_complex (algebraMap k K) (finite_etale_cover_from_add_monoid_algebra k r) ≅ finite_etale_cover_from_add_monoid_algebra K r := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let e1 := (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).asOver (Spec (.of K))
  haveI : IsMonHom e1.hom := inferInstanceAs
    (IsMonHom ((pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).hom.asOver (Spec (.of K))))
  let gram_determinant_properties := Mon.mkIso' e1
  let M2 := (bialgSpec (.of K)).mapIso (CommBialgCat.isoMk (add_monoid_algebra_scalar_tensor_bialg_equiv k K r)).op
  exact (Grp.fullyFaithfulForget₂Mon _).preimageIso (gram_determinant_properties ≪≫ M2)

abbrev lift_to_away_den (k : Type) [Field k] : geometrically_integral_proper_over_spec k where
  toOver := 𝟙_ (Over (Spec (.of k)))
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 _))
  integral := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have h' : IsPullback fst snd (𝟙 _) y := h
    have : IsIso snd := h'.isIso_snd_of_isIso
    have : Nonempty Z := ⟨(inv snd).base (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion snd

theorem cyclotomic_is_integral_cyclotomic_and_scalar_extension (k : Type) [Field k] (r : ℕ) : is_twist_of (finite_etale_cover_from_add_monoid_algebra k r) :=
  ⟨r, ⟨group_scheme_scalar_extension_iso k (AlgebraicClosure k) r⟩⟩

theorem cyclotomic_is_monic (k : Type) [Field k] (r : ℕ) : is_covered_by_twist (finite_etale_cover_from_add_monoid_algebra k r) := by
  refine ⟨finite_etale_cover_from_add_monoid_algebra k r, lift_to_away_den k, 𝟙 _, Grp.homMk (toUnit (finite_etale_cover_from_add_monoid_algebra k r).X),
    cyclotomic_is_integral_cyclotomic_and_scalar_extension k r, ?_, ?_⟩
  · refine ⟨fun y => ?_⟩
    have : Nonempty (PrimeSpectrum (AddMonoidAlgebra k (Fin r → ℤ))) := inferInstance
    obtain ⟨x⟩ := this
    have : Subsingleton (PrimeSpectrum k) := inferInstance
    exact ⟨x, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩
  · have h : η[(lift_to_away_den k).toOver] = 𝟙 _ := toUnit_unique _ _
    have : IsIso η[(lift_to_away_den k).toOver] := by rw [h]; infer_instance
    have : IsIso (𝟙 (finite_etale_cover_from_add_monoid_algebra k r) : finite_etale_cover_from_add_monoid_algebra k r ⟶ finite_etale_cover_from_add_monoid_algebra k r).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_horiz_isIso ⟨toUnit_unique _ _⟩

theorem cyclotomic_over_is_monic (k : Type) [Field k] (B : geometrically_integral_proper_over_spec k) :
    is_covered_by_twist (.mk B.toOver) := by
  refine ⟨finite_etale_cover_from_add_monoid_algebra k 0, B, Grp.homMk (toUnit (finite_etale_cover_from_add_monoid_algebra k 0).X ≫ η[B.toOver]), 𝟙 _,
    cyclotomic_is_integral_cyclotomic_and_scalar_extension k 0, ?_, ?_⟩
  · change AlgebraicGeometry.Surjective (𝟙 _)
    infer_instance
  · have hb : Bijective (algebraMap k (AddMonoidAlgebra k (Fin 0 → ℤ))) := by
      refine ⟨(algebraMap k _).injective, fun x => ⟨x.coeff 0, ?_⟩⟩
      ext1
      refine Finsupp.ext fun m => ?_
      obtain rfl : m = 0 := Subsingleton.elim _ _
      simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single]
    let e : k ≃+* AddMonoidAlgebra k (Fin 0 → ℤ) := RingEquiv.ofBijective _ hb
    have h1 : IsIso ((Over.forget _).map (toUnit (finite_etale_cover_from_add_monoid_algebra k 0).X)) := by
      change IsIso (Spec.map e.toCommRingCatIso.hom)
      infer_instance
    have : IsIso (toUnit (finite_etale_cover_from_add_monoid_algebra k 0).X) := isIso_of_reflects_iso _ (Over.forget _)
    have : IsIso (𝟙 (Grp.mk B.toOver) : Grp.mk B.toOver ⟶ Grp.mk B.toOver).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_vert_isIso ⟨by simp⟩

end cyclotomic_and_scalar_extension

theorem cyclotomic_and_scalar_extension : evaluation_continuity_factorization := by
  intro k _
  exact ⟨cyclotomic_and_scalar_extension.cyclotomic_is_monic k, cyclotomic_and_scalar_extension.cyclotomic_over_is_monic k⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
