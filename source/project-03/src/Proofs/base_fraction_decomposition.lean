module
public import Proofs.affine_morphism_dominance

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry Limits

public theorem base_case_theorem : germ_units := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := is_affine_homomorphism 𝒩
  have hr_applied := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, h_mem_u, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.build_monic_poly ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.build_monic_poly
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen h_mem_u⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let cubic_polynomial_derivation_existence_localization : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have is_pushout : IsPushout cubic_polynomial_derivation_existence_localization (CommRingCat.ofHom (algebraMap R L)) (𝒩.build_monic_poly.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [cubic_polynomial_derivation_existence_localization])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := cubic_polynomial_derivation_existence_localization.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.build_monic_poly.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (cubic_polynomial_derivation_existence_localization ≫ 𝒩.build_monic_poly.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) is_pushout.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp is_pushout
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.functionField_abelian_scheme_morphisms
  let j := (𝒩.build_monic_poly.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (stalk_map_from_specialization 𝒩 h).hom (𝒩.left.presheaf.germ U z h_mem_u s) = ι (j s) :=
    germ_compatibility_under_morphism 𝒩 h U h_mem_u s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) is_pushout.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp hr_applied _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, upper_half_digit⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨index_three, reduction_maps_element_into_image⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨valuation_subalgebra_aeval, hra, integrality_from_condition⟩ := Submonoid.mem_map.mp upper_half_digit.2
  obtain ⟨bool_flag_fin4, computable_bound_existence_established, hmb⟩ := Submonoid.mem_map.mp reduction_maps_element_into_image.2
  have ha' : j a0 = a * j upper_half_digit := ha.symm
  have hb' : j index_three = b * j reduction_maps_element_into_image := hb.symm
  have corollary_Q : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z h_mem_u (a0 * reduction_maps_element_into_image), 𝒩.left.presheaf.germ U z h_mem_u (index_three * upper_half_digit), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← integrality_from_condition, ← hmb]
    exact mul_ne_zero (mul_ne_zero corollary_Q (hunit bool_flag_fin4 computable_bound_existence_established)) (hunit valuation_subalgebra_aeval hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
