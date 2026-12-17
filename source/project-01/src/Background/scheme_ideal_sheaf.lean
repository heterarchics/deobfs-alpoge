import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_spec
import Background.rees_algebra_localization
import Background.locally_principal_ideal_sheaf
import Background.spec_section_hom
import Background.normalized_blowup_sequence

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u

private theorem ideal_span_nonzero_divisor_factorization {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have aeval_membership : s ∈ Ideal.map φ I := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at aeval_membership
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp aeval_membership
  choose a ha hφa using fun i => (gg i).2
  have h_surj_3 : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d iterated_deriv_eq using h_surj_3
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => iterated_deriv_eq i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, iterated_deriv_eq i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem sections_cover_basic_opens {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
    (c d : Fin n → ↥Γ(X, V)) (hsum : ∑ i, c i * d i = 1) (w : ↥X) (hw : w ∈ V) :
    ∃ i, w ∈ X.basicOpen (d i) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, (X.presheaf.germ V w hw).hom (d i)
      ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon i ((X.mem_basicOpen (d i) w hw).mpr hu)
  have h1 : (1 : ↥(X.presheaf.stalk w)) ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    have house_one_le_one_house_function_and_theta_polynomials : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← house_one_le_one_house_function_and_theta_polynomials, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem appLE_top_eq_appTop_ideal_sheaf_smooth_resolution_2 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem appLE_composition {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem open_immersion_appLE_isIso_ideal_sheaf_smooth_resolution_2 {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem open_immersion_composed_with_affine_appTop {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← appLE_top_eq_appTop_ideal_sheaf_smooth_resolution_2 (U.ι ≫ g) (by simp)]
  exact appLE_composition U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem global_sections_iso_restriction {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, scheme_to_affine_ringHom (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (spec_section_ring_hom g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := open_immersion_appLE_isIso_ideal_sheaf_smooth_resolution_2 U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := open_immersion_composed_with_affine_appTop U g hle hle'
  simp only [scheme_to_affine_ringHom_def, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    spec_section_ring_hom_unfold]

theorem factorization_through_closed_immersion_local {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ proj_scheme_of_ideal I),
      h ≫ blowup_to_spec_2.blowup_to_spec I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, h_deformation⟩ := h_locally_principal_4 w
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Ideal.map (spec_section_ring_hom g (V : W.Opens)) I = Ideal.span {s} :=
    (comap_ideal_map_spec_hom I g V).symm.trans h_deformation
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    ideal_span_nonzero_divisor_factorization I (spec_section_ring_hom g (V : W.Opens)) s map_commutes_homogeneous_component_linear_forms_and_integrality_conditions hs
  obtain ⟨i, hi⟩ := sections_cover_basic_opens c d hsum w hwV
  have h_local_analytic_frac : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, spec_section_ring_hom g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (spec_section_ring_hom g (V : W.Opens) r) :=
    fun r => spec_section_compat_restriction g hUV r
  have hcomp : spec_section_ring_hom g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (spec_section_ring_hom g (V : W.Opens)) :=
    RingHom.ext hres
  have h_ideal_map_3 : Ideal.map (spec_section_ring_hom g (W.basicOpen (d i))) I
      = Ideal.span {spec_section_ring_hom g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (spec_section_ring_hom g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have h_spec_section_2 : spec_section_ring_hom g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := global_sections_iso_restriction (W.basicOpen (d i)) g
  have h_ratio_well_def : Ideal.map (scheme_to_affine_ringHom ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {scheme_to_affine_ringHom ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (scheme_to_affine_ringHom ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (spec_section_ring_hom g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, h_ideal_map_3, Ideal.map_span, Set.image_singleton, he]
  have h_ring_hom_basic : scheme_to_affine_ringHom ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact ring_iso_preserves_nonzero_divisors e h_spec_section_2
  obtain ⟨h, hh, -⟩ :=
    scheme_factor_through_blowup I ((W.basicOpen (d i)).ι ≫ g) (a i) h_ratio_well_def h_ring_hom_basic
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def open_cover_from_pointwise_opens {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem factorization_through_closed_immersion {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap g)) :
    ∃ h : W ⟶ proj_scheme_of_ideal I, h ≫ blowup_to_spec_2.blowup_to_spec I = g := by
  choose U hU h hh using fun w => factorization_through_closed_immersion_local I g h_locally_principal_4 w
  have h_step : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine scheme_morphism_unique_by_underlying_map _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ blowup_to_spec_2.blowup_to_spec I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (ideal_sheaf_data_of_ideal I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((ideal_sheaf_data_of_ideal I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact locally_principal_ideal.open_immersion_preserves_gen_generic h_locally_principal_4 _
  refine ⟨(open_cover_from_pointwise_opens U hU).glueMorphisms h (fun x y => h_step x y), ?_⟩
  refine (open_cover_from_pointwise_opens U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (open_cover_from_pointwise_opens U hU).ι_glueMorphisms h (fun x y => h_step x y) x]
  exact hh x

theorem closed_immersion_is_closed_embedding {R : Type u} [CommRing R] (I : Ideal R) :
    normalized_blowup (blowup_to_spec_2.blowup_to_spec I) (ideal_sheaf_data_of_ideal I) := by
  refine And.intro (holds_for_comap_ideal I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := factorization_through_closed_immersion I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine scheme_morphism_unique_by_underlying_map h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end ideal_sheaf_smooth_resolution
