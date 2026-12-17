import Proofs.spec_affine_open_morphism

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem is_iso_restriction_on_affine_open {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J) {A A' : Subalgebra k K} (h_le_a : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) ≫ ι)
    {W : X'.Opens} (applied : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : divisibility_condition_on_sections π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, h_q_pow_le_rho⟩ := exists_spec_map_from_affine_open hπ h_le_a left_kernel_of_one_minus_eps u hu l hua hgen ha hι' applied hW hC
  have hρ : (applied.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, h_q_pow_le_rho, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (applied.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((applied.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ applied.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (scheme_to_spec_ring_hom g).hom) hA
  simp only [scheme_to_spec_ring_hom_compat_Spec_map, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have kernel_nonzero : Subalgebra.inclusion h_le_a (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := ring_hom_uniqueness_adjoin h_le_a u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (nonzero_element_is_nonzero_divisor_on_open (ι' ⁻¹ᵁ W) kernel_nonzero)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact scheme_to_spec_ring_hom_injective (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem exists_affine_open_containing_point_open_immersion_and_ideal_sheaf_lifting {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J) {A A' : Subalgebra k K} (h_le_a : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      divisibility_condition_on_sections π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, h_local_generator, h_min_model, hf, fiber_product_construction⟩ := invertible_sheaf_local_generator hπ.1 hx
  have h_deformation : Ideal.span {f} =
      Ideal.span (Set.range fun m => (section_map_from_spec_open π ι W₀.1 h_min_model).hom (am m)) := by
    rw [← fiber_product_construction, comap_ideal_on_affine_open J π ι W₀ h_min_model, left_kernel_of_one_minus_eps, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, (section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l) = v * f := by
    have hmem : (section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l) ∈ Ideal.span {f} :=
      h_deformation ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (section_map_from_spec_open π ι W₀.1 h_min_model).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (section_map_from_spec_open π ι W₀.1 h_min_model).hom (am m)) :=
      h_deformation ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := h_local_generator
  have happ := section_map_compatibility_open_immersion_and_ideal_sheaf_lifting π ι (Subalgebra.inclusion h_le_a).toRingHom ι' hι' W₀.1 h_min_model
  have hβ : ∀ a : A, ι'.app W₀.1 ((section_map_from_spec_open π ι W₀.1 h_min_model).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion h_le_a a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((section_map_from_spec_open π ι W₀.1 h_min_model).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have kernel_nonzero : ι'.app W₀.1 ((section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion h_le_a (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l)) := by
    conv_lhs => rw [boolean_component_weight, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ kernel_nonzero (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans h_min_model,
    divisibility_from_principal_ideal left_kernel_of_one_minus_eps W₀ h_min_model f hf fiber_product_construction l v boolean_component_weight, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem is_open_immersion_from_conditions {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    {A A' : Subalgebra k K} (h_le_a : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), divisibility_condition_on_sections π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, applied, hW, hC, hq⟩ :=
      exists_affine_open_containing_point_open_immersion_and_ideal_sheaf_lifting hπ h_le_a left_kernel_of_one_minus_eps u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, applied, hW, hC⟩, hq⟩
  · rintro ⟨W, applied, hW, hC⟩
    have := is_iso_restriction_on_affine_open hπ h_le_a left_kernel_of_one_minus_eps u hu l hua hgen ha hι' applied hW hC
    infer_instance

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
