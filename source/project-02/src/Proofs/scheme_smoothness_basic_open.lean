import Proofs.formal_smoothness_criterion
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve

lemma basic_open_membership_iff_nonvanishing {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (y : U) (a : Γ(X, U)) :
    (y : X) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf y).asIdeal := by
  let p : Spec Γ(X, U) := hU.primeIdealOf y
  have hp : hU.fromSpec p = y := hU.fromSpec_primeIdealOf y
  rw [← hp]
  change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

lemma generic_point_in_cover_component {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩

lemma function_field_germ_compatibility {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) (g : Γ(X, W)) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.germ W y hy).hom g) =
      (X.presheaf.germ W (genericPoint X) (generic_point_in_cover_component W y hy)).hom g :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy ((genericPoint_spec X).specializes trivial) g

theorem local_deriv_bound (extended_scheme_structure_instance : large_curve_properties_bundle) {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : smooth_proper_integral_curve E) [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A)) (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a, e (section_ring_hom f a) = algebraMap A C.field a) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U))
    (hc : good_parametrization_structure f U δ) (y : 𝒳) (hy : y ∈ U) :
    (f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a) := by
  obtain ⟨V, h, hU, hV, d, nat_degree_le_delta, hd, -⟩ := hc
  let unit_is_type_valued : U := ⟨y, hy⟩
  have hfy : f y ∈ V := h hy
  let v_image : V := ⟨f y, hfy⟩
  let R := Γ(Spec (.of A), V)
  let B := Γ(𝒳, U)
  let S := 𝒳.presheaf.stalk (unit_is_type_valued : 𝒳)
  let circuit_decomposition_def := (Spec (.of A)).presheaf.stalk (v_image : Spec (.of A))
  let solution_point_data := Γ(Spec (.of A), ⊤)
  letI : Algebra R B := (f.appLE V U h).hom.toAlgebra
  letI : Algebra B S := (𝒳.presheaf.germ U y hy).hom.toAlgebra
  letI : Algebra R circuit_decomposition_def := ((Spec (.of A)).presheaf.germ V (f y) hfy).hom.toAlgebra
  have : IsLocalization.AtPrime S (hU.primeIdealOf unit_is_type_valued).asIdeal := hU.isLocalization_stalk unit_is_type_valued
  have : IsLocalization.AtPrime circuit_decomposition_def (hV.primeIdealOf v_image).asIdeal := hV.isLocalization_stalk v_image
  letI : Algebra circuit_decomposition_def S := (f.stalkMap y).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R circuit_decomposition_def S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (𝒳.presheaf.germ U y hy).hom ((f.appLE V U h).hom r) =
      (f.stalkMap y).hom (((Spec (.of A)).presheaf.germ V (f y) hfy).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  letI : Algebra S C.field := (e.toRingHom.comp (algebraMap S 𝒳.functionField)).toAlgebra
  have : IsFractionRing S C.field :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  letI : Algebra circuit_decomposition_def C.field := ((algebraMap S C.field).comp (algebraMap circuit_decomposition_def S)).toAlgebra
  have : IsScalarTower circuit_decomposition_def S C.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A solution_point_data := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  letI : Algebra solution_point_data circuit_decomposition_def := ((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom.toAlgebra
  letI : Algebra A circuit_decomposition_def := ((algebraMap solution_point_data circuit_decomposition_def).comp (algebraMap A solution_point_data)).toAlgebra
  have : IsScalarTower A solution_point_data circuit_decomposition_def := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A solution_point_data := Algebra.FormallyUnramified.of_surjective (Algebra.ofId A solution_point_data)
    (fun x => ⟨(Scheme.ΓSpecIso (.of A)).hom x, by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
      simp⟩)
  have : IsLocalization.AtPrime circuit_decomposition_def ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨f y, trivial⟩
  have : Algebra.FormallyEtale solution_point_data circuit_decomposition_def := Algebra.FormallyEtale.of_isLocalization
    ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal.primeCompl
  have : Algebra.FormallyUnramified A circuit_decomposition_def := Algebra.FormallyUnramified.comp A solution_point_data circuit_decomposition_def
  have : IsScalarTower A circuit_decomposition_def C.field := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [← he a]
    change e _ = e (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField ((f.stalkMap y).hom
      (((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))))
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact congrArg e (function_field_germ_compatibility (X := 𝒳) (f ⁻¹ᵁ ⊤) y trivial _).symm)
  have hE : Module.finrank C.field Ω[C.field⁄E] = 1 := by
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := extended_scheme_structure_instance.separating_polynomial_def E C.field (extended_scheme_structure_instance.dedekind_valuation_local_props E C).1
    exact finrank_omega_one_from_bijective_smul E C.field t (hbij t ht)
  have key := index_type_constructor A R circuit_decomposition_def B S C.field E (hV.primeIdealOf v_image).asIdeal.primeCompl (hU.primeIdealOf unit_is_type_valued).asIdeal hE
    extended_scheme_structure_instance.rank extended_scheme_structure_instance.local_smoothness d hd
  refine key.trans ?_
  simp only [← nat_degree_le_delta]
  exact exists_congr fun a => (basic_open_membership_iff_nonvanishing hU unit_is_type_valued (d a)).symm

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
